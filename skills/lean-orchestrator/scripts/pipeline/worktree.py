#!/usr/bin/env python3
"""Worktrees for a Lean campaign that shares one Lake artifact cache: the shared prover tree (see
pool.py), landing worktrees, and the orchestrator's, the auditors' and the integrator's.

  new NAME [--base REF]    worktree <worktree_root>/NAME on branch work/NAME, with
                           <package_dir>/.lake/packages symlinked to packages_dir.  No build copy.
  sync NAME [--owned P]    merge the campaign branch into an idle worktree.  Refused while a
                           lake/lean process has its cwd there, or with uncommitted changes
                           outside the --owned paths (without --owned: any uncommitted change).
  remove NAME [--force]    delete the worktree and its branch.  Refused (without --force) if it
                           has unlanded commits, uncommitted changes or running lake/lean.

The config is a JSON file (--config, or $PIPELINE_CONFIG); see pipeline.example.json.
Environment variables are expanded in its strings; relative paths are relative to the file.
This module also holds the config and git helpers used by land.py.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

PATH_KEYS = ("repo", "integration_worktree", "worktree_root", "queue_dir", "packages_dir")
REQUIRED = PATH_KEYS + ("branch", "library")
DEFAULTS = {
    "remote": "origin", "package_dir": "lean", "static_cmd": None, "axiom_cmd": None,
    "hq_cmd": None, "build_threads": 4, "push": False, "non_lean_globs": [],
    "coauthor": "", "protected_globs": [], "lake_cmd": "lake",
    "approvals_dir": None, "require_review": False,
}
LEAN_PROCESSES = {"lake", "lean", "lean.real"}


class PipelineError(Exception):
    """An expected failure: printed without a traceback."""


class Config:
    def __init__(self, path: str | os.PathLike):
        path = Path(path).resolve()
        try:
            raw = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as e:
            raise PipelineError(f"cannot read config {path}: {e}")
        unknown = [k for k in raw if k not in DEFAULTS and k not in REQUIRED and not k.startswith("_")]
        missing = [k for k in REQUIRED if not raw.get(k)]
        if unknown or missing:
            raise PipelineError(f"config {path}: unknown keys {unknown}, missing keys {missing}")
        values = {**DEFAULTS, **{k: _expand(v) for k, v in raw.items() if not k.startswith("_")}}
        if values["approvals_dir"]:
            if "$" in values["approvals_dir"]:
                raise PipelineError(f"config {path}: unset environment variable in approvals_dir")
            values["approvals_dir"] = (path.parent / values["approvals_dir"]).resolve()
        for key in PATH_KEYS:
            if "$" in values[key]:
                raise PipelineError(f"config {path}: unset environment variable in {key}: {values[key]}")
            values[key] = (path.parent / values[key]).resolve()
        self.__dict__.update(values)
        if self.approvals_dir:
            for key in ("worktree_root", "queue_dir", "integration_worktree", "repo"):
                place = Path(values[key])
                if self.approvals_dir == place or place in self.approvals_dir.parents:
                    raise PipelineError(f"config {path}: approvals_dir lies inside {key}, where "
                                        "provers or packets can write; keep it apart")
        self.package_dir = self.package_dir.strip("/")
        if self.package_dir == ".":
            self.package_dir = ""

    @property
    def prefix(self) -> str:
        """Repo-relative prefix of the Lean package ('' or 'lean/')."""
        return self.package_dir + "/" if self.package_dir else ""


def _expand(value):
    if isinstance(value, str):
        return os.path.expandvars(value)
    if isinstance(value, list):
        return [_expand(v) for v in value]
    if isinstance(value, dict):
        return {k: _expand(v) for k, v in value.items()}
    return value


def run_git(cwd: Path, *args: str, check: bool = True, stdin: str | None = None,
            env: dict | None = None) -> subprocess.CompletedProcess:
    """git with replace refs ignored (GIT_NO_REPLACE_OBJECTS=1): every worktree can write
    `refs/replace/`, and a replace ref would change what a verified commit id names (its
    files, the diff the policy gate reads)."""
    p = subprocess.run(["git", "-c", "core.quotepath=off", *args], cwd=cwd, input=stdin,
                       capture_output=True, text=True, errors="replace",
                       env={**os.environ, **(env or {}), "GIT_NO_REPLACE_OBJECTS": "1"})
    if check and p.returncode:
        raise PipelineError(f"git {' '.join(args)} (in {cwd}) failed:\n{(p.stderr or p.stdout).strip()}")
    return p


def git(cwd: Path, *args: str) -> str:
    return run_git(cwd, *args).stdout.strip()


def is_ancestor(cwd: Path, old: str, new: str) -> bool:
    return run_git(cwd, "merge-base", "--is-ancestor", old, new, check=False).returncode == 0


def diff_files(cwd: Path, old: str, new: str) -> list[str]:
    out = run_git(cwd, "diff", "--name-only", "--no-renames", "-z", old, new).stdout
    return [f for f in out.split("\0") if f]


def symlinks_in(cwd: Path, commit: str, files: list[str]) -> list[str]:
    """The files that are symbolic links (mode 120000) in `commit`."""
    found = []
    for k in range(0, len(files), 500):
        out = run_git(cwd, "ls-tree", "-z", commit, "--", *files[k:k + 500]).stdout
        found += [e.split("\t", 1)[1] for e in out.split("\0") if e.startswith("120000 ")]
    return sorted(found)


def dirty_files(cwd: Path) -> list[str]:
    """Staged, unstaged and untracked (not ignored) paths."""
    out = run_git(cwd, "status", "--porcelain=v1", "-z", "--untracked-files=all", "--no-renames").stdout
    return [entry[3:] for entry in out.split("\0") if entry]


def ignored_files(cwd: Path) -> list[str]:
    """Ignored paths outside any `.lake/` directory (build output is not work)."""
    out = run_git(cwd, "status", "--porcelain=v1", "-z", "--ignored=matching", "--untracked-files=all",
                  "--no-renames").stdout
    return [e[3:] for e in out.split("\0")
            if e.startswith("!! ") and ".lake" not in Path(e[3:]).parts]


def under(path: str, roots: list[str]) -> bool:
    return any(path == r or path.startswith(r + "/") for r in roots)


def clean_owned(paths: list[str]) -> list[str]:
    """Normalise repo-relative owned paths; reject ones that would own everything."""
    result = []
    for p in paths:
        q = os.path.normpath(p)
        if os.path.isabs(q) or q == "." or q == ".." or q.startswith("../"):
            raise PipelineError(f"owned path must be a repo-relative path below the root: {p!r}")
        result.append(q)
    return result


def worktree_path(cfg: Config, name: str) -> Path:
    if not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9._-]*", name) or name.endswith((".", ".lock")) or ".." in name:
        raise PipelineError(f"invalid worktree name {name!r}")
    return cfg.worktree_root / name


def existing_worktree(cfg: Config, name: str) -> Path:
    path = worktree_path(cfg, name)
    if not (path / ".git").exists():
        raise PipelineError(f"no worktree at {path}")
    branch = git(path, "rev-parse", "--abbrev-ref", "HEAD")
    if branch != f"work/{name}":
        raise PipelineError(f"{path} is on {branch}, expected work/{name}")
    return path


def link_packages(cfg: Config, tree: Path) -> None:
    link = tree / cfg.package_dir / ".lake" / "packages"
    link.parent.mkdir(parents=True, exist_ok=True)
    if link.is_symlink():
        if Path(os.readlink(link)) == cfg.packages_dir:
            return
        link.unlink()
    elif link.exists():
        raise PipelineError(f"{link} exists and is not a symlink")
    link.symlink_to(cfg.packages_dir, target_is_directory=True)


def lean_processes(tree: Path, proc: Path = Path("/proc")) -> list[str]:
    """'pid name' of lake/lean processes whose cwd is inside `tree` (Linux /proc)."""
    tree = tree.resolve()
    found = []
    for entry in proc.iterdir():
        if not entry.name.isdigit():
            continue
        try:
            argv0 = (entry / "cmdline").read_bytes().split(b"\0")[0].decode(errors="replace")
            names = {Path(argv0).name, (entry / "comm").read_text().strip()}
            if names & LEAN_PROCESSES and Path(os.readlink(entry / "cwd")).is_relative_to(tree):
                found.append(f"{entry.name} {sorted(names & LEAN_PROCESSES)[0]}")
        except OSError:
            continue
    return found


def cmd_new(cfg: Config, name: str, base: str | None) -> Path:
    path = worktree_path(cfg, name)
    branch, base = f"work/{name}", base or cfg.branch
    if path.exists():
        raise PipelineError(f"{path} already exists")
    if not cfg.packages_dir.is_dir():
        raise PipelineError(f"packages_dir {cfg.packages_dir} is not a directory")
    flag = "-b"
    if run_git(cfg.repo, "rev-parse", "--verify", "-q", f"refs/heads/{branch}", check=False).returncode == 0:
        if not is_ancestor(cfg.repo, branch, base):
            raise PipelineError(f"branch {branch} exists and has commits that are not in {base}")
        flag = "-B"
    cfg.worktree_root.mkdir(parents=True, exist_ok=True)
    git(cfg.repo, "worktree", "add", "--quiet", "--no-track", flag, branch, str(path), base)
    link_packages(cfg, path)
    return path


def cmd_sync(cfg: Config, name: str, owned: list[str]) -> str:
    path, owned = existing_worktree(cfg, name), clean_owned(owned)
    busy = lean_processes(path)
    if busy:
        raise PipelineError(f"worktree {name} is busy (processes: {', '.join(busy)})")
    outside = [f for f in dirty_files(path) if not under(f, owned)]
    if outside:
        raise PipelineError("uncommitted changes outside the owned paths:\n  " + "\n  ".join(outside[:20]))
    p = run_git(path, "merge", "--no-edit", cfg.branch, check=False)
    if p.returncode:
        run_git(path, "merge", "--abort", check=False)
        raise PipelineError(f"merging {cfg.branch} failed; the worktree was left unchanged:\n"
                            f"{(p.stdout + p.stderr).strip()}")
    return git(path, "rev-parse", "HEAD")


def cmd_remove(cfg: Config, name: str, force: bool) -> None:
    path, branch = worktree_path(cfg, name), f"work/{name}"
    if not (path / ".git").exists():
        raise PipelineError(f"no worktree at {path}")
    has_branch = run_git(cfg.repo, "rev-parse", "--verify", "-q", f"refs/heads/{branch}",
                         check=False).returncode == 0
    if not force:
        existing_worktree(cfg, name)
        problems = []
        busy = lean_processes(path)
        if busy:
            problems.append(f"running processes: {', '.join(busy)}")
        dirty = dirty_files(path)
        if dirty:
            problems.append(f"{len(dirty)} uncommitted changes, e.g. {dirty[0]}")
        ignored = ignored_files(path)
        if ignored:
            problems.append(f"{len(ignored)} ignored files outside .lake/ (notes, logs, drafts?), "
                            f"e.g. {ignored[0]}")
        ahead = int(git(cfg.repo, "rev-list", "--count", f"{cfg.branch}..{branch}"))
        if ahead:
            problems.append(f"{ahead} commits not landed on {cfg.branch}")
        if problems:
            raise PipelineError(f"refusing to remove {name}: " + "; ".join(problems) + " (use --force)")
    git(cfg.repo, "worktree", "remove", "--force", str(path))
    if has_branch:
        git(cfg.repo, "branch", "-q", "-D", branch)


def add_config_argument(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--config", default=os.environ.get("PIPELINE_CONFIG"),
                        help="pipeline JSON config (default: $PIPELINE_CONFIG)")


def load_config(args: argparse.Namespace) -> Config:
    if not args.config:
        raise PipelineError("no config: pass --config or set PIPELINE_CONFIG")
    return Config(args.config)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(allow_abbrev=False, description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    add_config_argument(ap)
    sub = ap.add_subparsers(dest="command", required=True)
    p = sub.add_parser("new", allow_abbrev=False, help="create a worktree")
    p.add_argument("name")
    p.add_argument("--base", help="start point (default: the campaign branch)")
    p = sub.add_parser("sync", allow_abbrev=False, help="merge the campaign branch into an idle worktree")
    p.add_argument("name")
    p.add_argument("--owned", action="append", default=[], help="uncommitted changes allowed under this path")
    p = sub.add_parser("remove", allow_abbrev=False, help="delete a worktree and its branch")
    p.add_argument("name")
    p.add_argument("--force", action="store_true", help="discard unlanded and uncommitted work")
    args = ap.parse_args(argv)
    try:
        cfg = load_config(args)
        if args.command == "new":
            print(cmd_new(cfg, args.name, args.base))
        elif args.command == "sync":
            print(f"{args.name} synced to {cmd_sync(cfg, args.name, args.owned)[:12]}")
        else:
            cmd_remove(cfg, args.name, args.force)
            print(f"removed {args.name}")
    except PipelineError as e:
        print(f"worktree: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
