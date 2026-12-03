#!/usr/bin/env python3
"""The shared prover tree: every prover of a campaign works in ONE worktree, each in its own owned paths.

  new [--name pool]                  create the shared tree <worktree_root>/<name> (worktree.py new).
  sync [--name pool]                 fast-forward the shared tree to the campaign branch.  Uncommitted files that
                                     the incoming commits add, change or delete with the SAME result (a packet
                                     that has landed) are set aside first so the fast-forward can proceed; a file
                                     whose content differs is a conflict.  On a conflict or a failed fast-forward
                                     every file set aside is put back.
  extract PACKET --owned P [...]     make the landing worktree <worktree_root>/PACKET hold exactly the shared tree's
          [--name pool] [--reset]    owned paths on top of the campaign branch: copies, and deletions of files the
                                     packet deleted.  The landing worktree is cut now, or fast-forwarded if it
                                     exists; one holding unlanded commits (a rejected submission) is refused
                                     unless --reset, which resets it to the branch first.  Then `land.py submit
                                     PACKET` works on it as on any worktree.
  status [--name pool] [--owned P ...]
                                     list the shared tree's uncommitted paths; with --owned (every running and
                                     queued packet's owned paths), mark each path outside all of them STRAY: an
                                     edit no landing will carry, which every other prover's checks still see.

Why one tree: a worktree per prover means a Lean server per prover, and a server's private memory is dominated
by its index of the whole import closure (1-1.6 GB on a 14,500-module closure). Twenty such servers can fill a
per-user memory limit, at which point the page cache is squeezed out, every `.olean` read goes to disk and checks
time out. With one tree, one `lean_check.py daemon --workers N` serves every prover; the fixed cost is paid once
and a module one prover builds is there for all.

Rules that come with it. The shared tree has no commits of its own (its branch only fast-forwards). Provers run
no git commands in it, edit only their owned paths, import only landed modules or their own, and never stop the
check server or start another. The orchestrator runs `sync` after landings (a timer is enough) and `status`
with the owned paths of every live packet. `sync` and `extract` take an exclusive lock on the tree, so overlapping
runs are safe. Never kill processes by working directory in the shared tree: that kills every prover's processes
and the check server. Kill a job's own process tree only.
"""
from __future__ import annotations

import argparse
import fcntl
import os
import shutil
import subprocess
import sys
import time
from contextlib import contextmanager
from pathlib import Path

from worktree import (PipelineError, add_config_argument, clean_owned, cmd_new, diff_files, dirty_files,
                      existing_worktree, git, is_ancestor, load_config, run_git, under, worktree_path)


@contextmanager
def locked(cfg, name: str):
    """Exclusive lock for sync/extract on one shared tree (held for the whole operation)."""
    cfg.worktree_root.mkdir(parents=True, exist_ok=True)
    with open(cfg.worktree_root / f".{name}.lock", "w") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(handle, fcntl.LOCK_UN)


def blob(tree: Path, rev: str, path: str) -> bytes | None:
    """The bytes of `path` at `rev`, or None if it does not exist there (replace refs ignored)."""
    p = subprocess.run(["git", "cat-file", "blob", f"{rev}:{path}"], cwd=tree, capture_output=True,
                       env={**os.environ, "GIT_NO_REPLACE_OBJECTS": "1"})
    return p.stdout if p.returncode == 0 else None


def in_tree(tree: Path, rev: str) -> set[str]:
    return set(run_git(tree, "ls-tree", "-r", "-z", "--name-only", rev).stdout.split("\0")) - {""}


def read(path: Path) -> bytes | None:
    try:
        return path.read_bytes() if path.is_file() and not path.is_symlink() else None
    except OSError:
        return None


def cmd_sync(cfg, name: str) -> str:
    tree = existing_worktree(cfg, name)
    with locked(cfg, name):
        old, new = git(tree, "rev-parse", "HEAD"), git(tree, "rev-parse", cfg.branch)
        if old == new:
            return f"{name} at {old[:12]}"
        if not is_ancestor(tree, old, new):
            raise PipelineError(f"{name} has commits that are not on {cfg.branch}; the shared tree must have none")
        staged = run_git(tree, "diff", "--cached", "--name-only").stdout.split()
        if staged:
            raise PipelineError("the shared tree has staged changes (someone ran git in it; nothing changed): "
                                + ", ".join(staged[:10]))
        dirty, head_files = set(dirty_files(tree)), in_tree(tree, "HEAD")
        candidates = [f for f in diff_files(tree, old, new) if f in dirty]
        conflicts = [f for f in candidates if read(tree / f) != blob(tree, new, f)]
        if conflicts:
            raise PipelineError("uncommitted content differs from the branch (nothing changed):\n  "
                                + "\n  ".join(conflicts[:20]))
        # Set the landed copies aside by atomic rename, so that a prover writing one of them meanwhile is
        # detected (its bytes are compared again after the move) instead of silently lost.
        stash = cfg.worktree_root / f".{name}.sync" / time.strftime("%Y%m%dT%H%M%S")
        moved: list[str] = []
        restored: list[str] = []

        def undo() -> list[str]:
            kept = []
            for f in moved:
                src, dst = stash / f, tree / f
                if f in head_files:
                    if read(dst) not in (None, blob(tree, "HEAD", f)):   # written since: keep the prover's
                        kept.append(f)
                        continue
                elif dst.exists():
                    kept.append(f)
                    continue
                dst.parent.mkdir(parents=True, exist_ok=True)
                os.replace(src, dst)
            return kept

        try:
            for f in candidates:
                src, dst = tree / f, stash / f
                if not src.exists() and not src.is_symlink():
                    if f in head_files:          # deleted here and on the branch: let the merge delete it
                        run_git(tree, "checkout", "-q", "HEAD", "--", f)
                        restored.append(f)
                    continue
                dst.parent.mkdir(parents=True, exist_ok=True)
                os.replace(src, dst)
                moved.append(f)
                if read(dst) != blob(tree, new, f):
                    raise PipelineError(f"{f} changed during sync (nothing changed)")
                if f in head_files:
                    run_git(tree, "checkout", "-q", "HEAD", "--", f)
            p = run_git(tree, "merge", "-q", "--ff-only", cfg.branch, check=False)
            if p.returncode:
                raise PipelineError(f"fast-forward failed (nothing changed): {(p.stdout + p.stderr).strip()}")
        except Exception:
            for f in restored:
                (tree / f).unlink(missing_ok=True)
            kept = undo()
            if kept:
                sys.stderr.write("pool: written during sync, the copies set aside stay in "
                                 f"{stash}: {', '.join(kept)}\n")
            else:
                shutil.rmtree(stash, ignore_errors=True)
            raise
        shutil.rmtree(stash, ignore_errors=True)
        return (f"{name} {old[:12]} -> {new[:12]} ({len(moved) + len(restored)} landed copies set aside, "
                f"{len(dirty) - len(candidates)} other uncommitted paths kept)")


def cmd_extract(cfg, name: str, packet: str, owned: list[str], reset: bool = False) -> str:
    owned = clean_owned(owned)
    if not owned:
        raise PipelineError("extract needs at least one --owned path")
    tree = existing_worktree(cfg, name)
    land = worktree_path(cfg, packet)
    if land == tree:
        raise PipelineError("the landing worktree cannot be the shared tree")
    with locked(cfg, name):
        paths = [f for f in dirty_files(tree) if under(f, owned)]
        bad = [f for f in paths if (tree / f).is_symlink() or ((tree / f).exists() and not (tree / f).is_file())]
        if bad:
            raise PipelineError(f"not regular files (nothing copied): {', '.join(bad[:10])}")
        if (land / ".git").exists():
            existing_worktree(cfg, packet)
            if dirty_files(land):
                raise PipelineError(f"{land} has uncommitted changes; refusing to mix them with the extract")
            ahead = int(git(land, "rev-list", "--count", f"{cfg.branch}..HEAD"))
            if ahead and not reset:
                raise PipelineError(f"{land} holds {ahead} commits not on {cfg.branch} (a rejected submission?); "
                                    "pass --reset to start it again from the branch")
            run_git(land, "reset", "-q", "--hard", cfg.branch)
        else:
            cmd_new(cfg, packet, None)
        copied = deleted = 0
        for f in paths:
            src, dst = tree / f, land / f
            if src.exists():
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)
                copied += 1
            elif dst.exists() or dst.is_symlink():
                dst.unlink()                     # the packet deleted a landed file of its own
                deleted += 1
        return f"{packet}: {copied} files copied, {deleted} deleted, from {name} to {land}"


def cmd_status(cfg, name: str, owned: list[str]) -> tuple[str, int]:
    tree = existing_worktree(cfg, name)
    owned = clean_owned(owned)
    lines, stray = [], 0
    for f in sorted(dirty_files(tree)):
        mark = ""
        if owned and not under(f, owned):
            mark, stray = "STRAY ", stray + 1
        lines.append(f"{mark}{f}")
    lines.append(f"{len(lines)} uncommitted paths" + (f", {stray} STRAY" if owned else ""))
    return "\n".join(lines), stray


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(allow_abbrev=False, description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    add_config_argument(ap)
    sub = ap.add_subparsers(dest="command", required=True)
    for cmd in ("new", "sync"):
        p = sub.add_parser(cmd, allow_abbrev=False)
        p.add_argument("--name", default="pool")
    p = sub.add_parser("extract", allow_abbrev=False)
    p.add_argument("packet")
    p.add_argument("--owned", action="append", default=[])
    p.add_argument("--name", default="pool")
    p.add_argument("--reset", action="store_true", help="reset a landing worktree holding unlanded commits")
    p = sub.add_parser("status", allow_abbrev=False)
    p.add_argument("--owned", action="append", default=[], help="owned paths of every live packet")
    p.add_argument("--name", default="pool")
    args = ap.parse_args(argv)
    try:
        cfg = load_config(args)
        if args.command == "new":
            print(cmd_new(cfg, args.name, None))
        elif args.command == "sync":
            print(cmd_sync(cfg, args.name))
        elif args.command == "extract":
            print(cmd_extract(cfg, args.name, args.packet, args.owned, args.reset))
        else:
            text, stray = cmd_status(cfg, args.name, args.owned)
            print(text)
            return 3 if stray else 0
    except PipelineError as e:
        print(f"pool: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
