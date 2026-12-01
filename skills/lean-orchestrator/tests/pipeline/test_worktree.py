"""Tests of worktree.py on a temporary git repository (no Lean needed)."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts' / 'pipeline'))
sys.dont_write_bytecode = True
import worktree as W  # noqa: E402

GIT_ENV = {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.invalid",
           "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.invalid",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}


def commit(tree: Path, files: dict, message: str = "c") -> str:
    for name, text in files.items():
        path = tree / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    W.git(tree, "add", "--", *files)
    W.git(tree, "commit", "-q", "-m", message)
    return W.git(tree, "rev-parse", "HEAD")


class WorktreeTest(unittest.TestCase):
    def setUp(self):
        saved = dict(os.environ)
        self.addCleanup(lambda: (os.environ.clear(), os.environ.update(saved)))
        os.environ.update(GIT_ENV)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        repo = self.root / "repo"
        repo.mkdir()
        (self.root / "packages").mkdir()
        (self.root / "packages" / "keep").write_text("dependency")
        W.git(repo, "init", "-q", "-b", "campaign")
        commit(repo, {".gitignore": "lean/.lake/\n", "lean/A.lean": "def a := 1\n"})
        os.environ["TOY_ROOT"] = str(self.root)
        (self.root / "config.json").write_text(json.dumps({
            "repo": "$TOY_ROOT/repo", "branch": "campaign", "library": "A", "integration_worktree": "int",
            "worktree_root": "wt", "queue_dir": "queue", "packages_dir": "packages"}))
        self.cfg = W.Config(self.root / "config.json")

    def test_replace_refs_ignored(self):
        # REVIEW-4 F3: a prover's worktree can write refs/replace/; git as the pipeline runs it
        # must still read the verified commit's own files and diff.
        repo = self.root / "repo"
        good = W.git(repo, "rev-parse", "HEAD")
        evil = commit(repo, {"lean/lakefile.toml": "evil\n"})
        W.git(repo, "reset", "-q", "--hard", good)
        subprocess.run(["git", "replace", good, evil], cwd=repo, check=True)
        plain = subprocess.run(["git", "ls-tree", "-r", "--name-only", good], cwd=repo,
                               capture_output=True, text=True).stdout
        self.assertIn("lean/lakefile.toml", plain)                       # the attack works
        self.assertNotIn("lean/lakefile.toml", W.git(repo, "ls-tree", "-r", "--name-only", good))

    def test_config_errors(self):
        for content in ({"repo": "x"}, {"nonsense": 1}):
            (self.root / "bad.json").write_text(json.dumps(content))
            with self.assertRaises(W.PipelineError):
                W.Config(self.root / "bad.json")
        # approvals inside a place that provers or packets can write
        good = json.loads((self.root / "config.json").read_text())
        for inside in ("wt/approvals", "queue", "queue/a", "int/x", "$TOY_ROOT/repo/approvals"):
            (self.root / "bad.json").write_text(json.dumps({**good, "approvals_dir": inside}))
            with self.assertRaisesRegex(W.PipelineError, "approvals_dir lies inside"):
                W.Config(self.root / "bad.json")
        (self.root / "ok.json").write_text(json.dumps({**good, "approvals_dir": "approvals"}))
        self.assertEqual(W.Config(self.root / "ok.json").approvals_dir, self.root / "approvals")

    def test_new_links_packages_and_remove_keeps_them(self):
        path = W.cmd_new(self.cfg, "p1", None)
        link = path / "lean" / ".lake" / "packages"
        self.assertTrue(link.is_symlink())
        self.assertEqual((link / "keep").read_text(), "dependency")
        self.assertEqual(W.git(path, "rev-parse", "--abbrev-ref", "HEAD"), "work/p1")
        self.assertEqual(W.dirty_files(path), [])
        W.cmd_remove(self.cfg, "p1", force=False)
        self.assertFalse(path.exists())
        self.assertTrue((self.root / "packages" / "keep").exists())

    def test_bad_names_and_owned_paths(self):
        for name in ("../x", "-x", "a/b", "x.lock", ""):
            with self.assertRaises(W.PipelineError):
                W.worktree_path(self.cfg, name)
        for owned in (".", "..", "/etc", "a/../.."):
            with self.assertRaises(W.PipelineError):
                W.clean_owned([owned])

    def test_remove_refuses_unlanded_and_uncommitted(self):
        path = W.cmd_new(self.cfg, "p1", None)
        (path / "lean" / "New.lean").write_text("x\n")
        with self.assertRaisesRegex(W.PipelineError, "uncommitted"):
            W.cmd_remove(self.cfg, "p1", force=False)
        commit(path, {"lean/New.lean": "x\n"})
        with self.assertRaisesRegex(W.PipelineError, "not landed"):
            W.cmd_remove(self.cfg, "p1", force=False)
        W.cmd_remove(self.cfg, "p1", force=True)
        self.assertEqual(W.git(self.cfg.repo, "branch", "--list", "work/p1"), "")

    def test_remove_refuses_ignored_files(self):
        path = W.cmd_new(self.cfg, "p2", None)
        exclude = Path(W.git(path, "rev-parse", "--git-path", "info/exclude"))
        exclude = exclude if exclude.is_absolute() else path / exclude
        exclude.parent.mkdir(parents=True, exist_ok=True)
        exclude.write_text("*.log\n")
        (path / "lean" / ".lake" / "build").mkdir(parents=True)
        (path / "lean" / ".lake" / "build" / "x.log").write_text("build output\n")
        W.cmd_remove(self.cfg, "p2", force=False)                    # only build output: fine
        path = W.cmd_new(self.cfg, "p2", None)
        (path / "lean" / "notes.log").write_text("my notes\n")
        with self.assertRaisesRegex(W.PipelineError, "ignored files outside .lake/.*notes.log"):
            W.cmd_remove(self.cfg, "p2", force=False)

    def test_sync(self):
        path = W.cmd_new(self.cfg, "p1", None)
        tip = commit(self.cfg.repo, {"lean/B.lean": "def b := 2\n"})
        (path / "lean" / "Mine.lean").write_text("wip\n")
        with self.assertRaisesRegex(W.PipelineError, "outside"):
            W.cmd_sync(self.cfg, "p1", [])
        with self.assertRaisesRegex(W.PipelineError, "outside"):
            W.cmd_sync(self.cfg, "p1", ["lean/Other"])
        self.assertEqual(W.cmd_sync(self.cfg, "p1", ["lean/Mine.lean"]), tip)
        self.assertEqual((path / "lean" / "Mine.lean").read_text(), "wip\n")

    def test_sync_conflict_leaves_worktree_unchanged(self):
        path = W.cmd_new(self.cfg, "p1", None)
        mine = commit(path, {"lean/A.lean": "def a := 2\n"})
        commit(self.cfg.repo, {"lean/A.lean": "def a := 3\n"})
        with self.assertRaisesRegex(W.PipelineError, "unchanged"):
            W.cmd_sync(self.cfg, "p1", [])
        self.assertEqual(W.git(path, "rev-parse", "HEAD"), mine)
        self.assertEqual(W.dirty_files(path), [])

    def test_busy_worktree(self):
        path = W.cmd_new(self.cfg, "p1", None)
        fake = self.root / "bin" / "lake"
        fake.parent.mkdir()
        shutil.copy(shutil.which("sleep"), fake)
        child = subprocess.Popen([str(fake), "30"], cwd=path / "lean")
        self.addCleanup(child.wait)
        self.addCleanup(child.kill)
        for _ in range(100):
            if W.lean_processes(path):
                break
            time.sleep(0.01)
        with self.assertRaisesRegex(W.PipelineError, "busy"):
            W.cmd_sync(self.cfg, "p1", [])
        with self.assertRaisesRegex(W.PipelineError, "running"):
            W.cmd_remove(self.cfg, "p1", force=False)


if __name__ == "__main__":
    unittest.main()
