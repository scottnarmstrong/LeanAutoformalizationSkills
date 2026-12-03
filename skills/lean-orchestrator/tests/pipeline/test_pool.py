"""Tests of pool.py (the shared prover tree) on a temporary git repository (no Lean needed)."""
import json
import os
import sys
import tempfile
import threading
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts' / 'pipeline'))
sys.dont_write_bytecode = True
import worktree as W  # noqa: E402
import pool  # noqa: E402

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


class PoolTest(unittest.TestCase):
    def setUp(self):
        saved = dict(os.environ)
        self.addCleanup(lambda: (os.environ.clear(), os.environ.update(saved)))
        os.environ.update(GIT_ENV)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.repo = self.root / "repo"
        self.repo.mkdir()
        (self.root / "packages").mkdir()
        W.git(self.repo, "init", "-q", "-b", "campaign")
        commit(self.repo, {".gitignore": "lean/.lake/\n", "lean/A.lean": "def a := 1\n"})
        os.environ["TOY_ROOT"] = str(self.root)
        (self.root / "config.json").write_text(json.dumps({
            "repo": "$TOY_ROOT/repo", "branch": "campaign", "library": "A", "integration_worktree": "int",
            "worktree_root": "wt", "queue_dir": "queue", "packages_dir": "packages"}))
        self.cfg = W.Config(self.root / "config.json")
        self.pool = W.cmd_new(self.cfg, "pool", None)
        # two provers at work in the shared tree, each in its own owned directory
        self.write("lean/P1/X.lean", "theorem x : True := trivial\n")
        self.write("lean/P1/Y.lean", "theorem y : True := trivial\n")
        self.write("lean/P2/Z.lean", "theorem z : True := trivial\n")

    def write(self, name, text, tree=None):
        path = (tree or self.pool) / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def land(self, files: dict) -> str:
        """What the integrator does: the packet's files become commits on the campaign branch."""
        return commit(self.repo, files, "land")

    def test_extract_copies_only_the_packets_owned_files(self):
        out = pool.cmd_extract(self.cfg, "pool", "p1", ["lean/P1"])
        self.assertIn("2 files copied", out)
        land = self.root / "wt" / "p1"
        self.assertEqual(sorted(W.dirty_files(land)), ["lean/P1/X.lean", "lean/P1/Y.lean"])
        self.assertFalse((land / "lean/P2").exists())
        self.assertEqual(sorted(W.dirty_files(self.pool)),
                         ["lean/P1/X.lean", "lean/P1/Y.lean", "lean/P2/Z.lean"])   # the pool is untouched

    def test_extract_refuses_a_dirty_landing_worktree(self):
        pool.cmd_extract(self.cfg, "pool", "p1", ["lean/P1"])
        with self.assertRaises(W.PipelineError):
            pool.cmd_extract(self.cfg, "pool", "p1", ["lean/P1"])
        with self.assertRaises(W.PipelineError):
            pool.cmd_extract(self.cfg, "pool", "pool", ["lean/P1"])

    def test_sync_drops_landed_copies_and_keeps_other_work(self):
        self.land({"lean/P1/X.lean": "theorem x : True := trivial\n",
                   "lean/P1/Y.lean": "theorem y : True := trivial\n",
                   "lean/B.lean": "def b := 2\n"})
        out = pool.cmd_sync(self.cfg, "pool")
        self.assertIn("2 landed copies set aside", out)
        self.assertEqual(W.git(self.pool, "rev-parse", "HEAD"), W.git(self.repo, "rev-parse", "campaign"))
        self.assertEqual(W.dirty_files(self.pool), ["lean/P2/Z.lean"])
        self.assertEqual((self.pool / "lean/B.lean").read_text(), "def b := 2\n")
        self.assertIn("at", pool.cmd_sync(self.cfg, "pool"))                         # idempotent

    def test_sync_restores_identical_tracked_edits(self):
        # a discharge packet edited a landed file; it lands; the pool's identical edit is restored
        self.write("lean/A.lean", "def a := 3\n")
        self.land({"lean/A.lean": "def a := 3\n"})
        self.assertIn("1 landed copies set aside", pool.cmd_sync(self.cfg, "pool"))
        self.assertEqual((self.pool / "lean/A.lean").read_text(), "def a := 3\n")
        self.assertNotIn("lean/A.lean", W.dirty_files(self.pool))

    def test_sync_refuses_a_conflict_and_changes_nothing(self):
        head = W.git(self.pool, "rev-parse", "HEAD")
        self.land({"lean/P1/X.lean": "theorem x : 1 = 1 := rfl\n"})        # differs from the pool's copy
        with self.assertRaises(W.PipelineError) as e:
            pool.cmd_sync(self.cfg, "pool")
        self.assertIn("lean/P1/X.lean", str(e.exception))
        self.assertEqual(W.git(self.pool, "rev-parse", "HEAD"), head)
        self.assertEqual((self.pool / "lean/P1/X.lean").read_text(), "theorem x : True := trivial\n")

    def test_sync_refuses_commits_in_the_pool(self):
        commit(self.pool, {"lean/P2/Z.lean": "theorem z : True := trivial\n"}, "a prover committed")
        self.land({"lean/B.lean": "def b := 2\n"})
        with self.assertRaises(W.PipelineError):
            pool.cmd_sync(self.cfg, "pool")


    def test_overlapping_syncs_are_serialized(self):
        # review finding 1: two syncs at once could delete a landed file for good
        self.land({"lean/P1/X.lean": "theorem x : True := trivial\n",
                   "lean/P1/Y.lean": "theorem y : True := trivial\n"})
        errors = []
        def run():
            try:
                pool.cmd_sync(self.cfg, "pool")
            except Exception as e:            # noqa: BLE001
                errors.append(e)
        threads = [threading.Thread(target=run) for _ in range(4)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(errors, [])
        self.assertEqual((self.pool / "lean/P1/X.lean").read_text(), "theorem x : True := trivial\n")
        self.assertEqual(W.dirty_files(self.pool), ["lean/P2/Z.lean"])

    def test_failed_fast_forward_changes_nothing(self):
        # review finding 2: an untracked file where the landing adds a directory
        self.write("lean/A.lean", "def a := 3\n")                     # identical to the landing below
        self.write("lean/P2/Q", "a file\n")
        self.land({"lean/A.lean": "def a := 3\n", "lean/P2/Q/R.lean": "def r := 0\n",
                   "lean/P1/X.lean": "theorem x : True := trivial\n"})
        head = W.git(self.pool, "rev-parse", "HEAD")
        with self.assertRaises(W.PipelineError):
            pool.cmd_sync(self.cfg, "pool")
        self.assertEqual(W.git(self.pool, "rev-parse", "HEAD"), head)
        self.assertEqual((self.pool / "lean/A.lean").read_text(), "def a := 3\n")
        self.assertEqual((self.pool / "lean/P1/X.lean").read_text(), "theorem x : True := trivial\n")
        self.assertEqual((self.pool / "lean/P2/Q").read_text(), "a file\n")
        self.assertFalse(any((self.root / "wt").glob(".pool.sync/*")))   # set-aside copies put back

    def test_sync_refuses_staged_changes(self):
        W.git(self.pool, "add", "lean/P2/Z.lean")
        self.land({"lean/B.lean": "def b := 2\n"})
        with self.assertRaises(W.PipelineError) as e:
            pool.cmd_sync(self.cfg, "pool")
        self.assertIn("staged", str(e.exception))

    def test_sync_accepts_a_deletion_that_landed(self):
        # review finding 15: deleted here and on the branch is not a conflict
        commit(self.repo, {"lean/Old.lean": "def o := 0\n"})
        pool.cmd_sync(self.cfg, "pool")
        (self.pool / "lean/Old.lean").unlink()
        W.git(self.repo, "rm", "-q", "lean/Old.lean")
        W.git(self.repo, "commit", "-q", "-m", "drop Old")
        pool.cmd_sync(self.cfg, "pool")
        self.assertFalse((self.pool / "lean/Old.lean").exists())
        self.assertNotIn("lean/Old.lean", W.dirty_files(self.pool))

    def test_extract_mirrors_deletions_and_resets_on_request(self):
        # review finding 4: a rejected submission's worktree must not carry stale files into a new extract
        commit(self.repo, {"lean/P1/Old.lean": "def o := 0\n"})
        pool.cmd_sync(self.cfg, "pool")
        land = self.root / "wt" / "p1"
        pool.cmd_extract(self.cfg, "pool", "p1", ["lean/P1"])
        W.git(land, "add", "-A")
        W.git(land, "commit", "-q", "-m", "rejected submission")
        (self.pool / "lean/P1/Old.lean").unlink()                       # the prover deletes its old file
        with self.assertRaises(W.PipelineError):
            pool.cmd_extract(self.cfg, "pool", "p1", ["lean/P1"])
        out = pool.cmd_extract(self.cfg, "pool", "p1", ["lean/P1"], reset=True)
        self.assertIn("1 deleted", out)
        self.assertFalse((land / "lean/P1/Old.lean").exists())
        self.assertEqual(sorted(W.dirty_files(land)), ["lean/P1/Old.lean", "lean/P1/X.lean", "lean/P1/Y.lean"])

    def test_extract_checks_every_file_before_copying(self):
        (self.pool / "lean/P1/link.lean").symlink_to(self.pool / "lean/A.lean")
        with self.assertRaises(W.PipelineError):
            pool.cmd_extract(self.cfg, "pool", "p1", ["lean/P1"])
        self.assertFalse((self.root / "wt" / "p1").exists())             # nothing half-made

    def test_status_marks_stray_edits(self):
        self.write("lean/A.lean", "def a := 9\n")                     # an edit outside every owned path
        text, stray = pool.cmd_status(self.cfg, "pool", ["lean/P1", "lean/P2"])
        self.assertEqual(stray, 1)
        self.assertIn("STRAY lean/A.lean", text)
        self.assertEqual(pool.cmd_status(self.cfg, "pool", [])[1], 0)

if __name__ == "__main__":
    unittest.main()
