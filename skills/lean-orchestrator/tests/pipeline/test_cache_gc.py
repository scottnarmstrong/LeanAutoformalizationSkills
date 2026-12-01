"""Tests for cache_gc.py on a synthetic Lake cache.

Run: python3 -m unittest tests.test_cache_gc   (from the pipeline directory)
"""
import io
import json
import os
import sys
import tempfile
import time
import unittest
from contextlib import redirect_stdout
from unittest import mock

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "scripts", "pipeline"))
import cache_gc  # noqa: E402

DAY = 86400


class TestGc(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.cache = os.path.join(self.tmp.name, "cache")
        os.makedirs(os.path.join(self.cache, "artifacts"))
        self.n = 0
        self.now = time.time()

    def art(self, size=1000, age_days=10):
        self.n += 1
        name = "%016x.olean" % self.n
        path = os.path.join(self.cache, "artifacts", name)
        with open(path, "wb") as f:
            f.write(b"x" * size)
        t = self.now - age_days * DAY
        os.utime(path, (t, t))
        return name

    def entry(self, scope, key, arts, age_days=10):
        d = os.path.join(self.cache, "outputs", scope)
        os.makedirs(d, exist_ok=True)
        path = os.path.join(d, key + ".json")
        with open(path, "w") as f:
            json.dump({"data": {"o": arts}}, f)
        t = self.now - age_days * DAY
        os.utime(path, (t, t))
        return path

    def plan(self, max_bytes, **kw):
        return cache_gc.plan(self.cache, "mine", max_bytes, now=self.now, **kw)

    def test_evicts_oldest_until_under_budget(self):
        old, older, new = self.art(), self.art(), self.art()
        self.entry("mine", "a", [old], age_days=5)
        self.entry("mine", "b", [older], age_days=9)
        self.entry("mine", "c", [new], age_days=1)          # recent: kept
        total = cache_gc.plan(self.cache, "mine", 10 ** 9, now=self.now)["total_bytes"]
        p = self.plan(total - 1)                             # must free a little: only the oldest goes
        self.assertEqual(p["delete_artifacts"], [older])
        self.assertTrue(p["under_budget"])
        p = self.plan(0)                                     # unreachable: recent entry stays
        self.assertEqual(sorted(p["delete_artifacts"]), sorted([old, older]))
        self.assertFalse(p["under_budget"])

    def test_other_scopes_and_traces_protect(self):
        shared, traced, plain = self.art(), self.art(), self.art()
        self.entry("mine", "a", [shared])
        self.entry("dep", "z", [shared])
        self.entry("mine", "b", [traced])
        self.entry("mine", "c", [plain])
        wt = os.path.join(self.tmp.name, "wt")
        os.makedirs(os.path.join(wt, ".lake", "build", "lib"))
        with open(os.path.join(wt, ".lake", "build", "lib", "M.trace"), "w") as f:
            json.dump({"outputs": {"o": [traced]}}, f)
        p = self.plan(0, worktrees=[wt])
        self.assertEqual(p["delete_artifacts"], [plain])
        self.assertEqual(len(p["delete_outputs"]), 2)        # a (entry only) and c
        self.assertTrue(all("/dep/" not in x for x in p["delete_outputs"]))

    def test_hardlinked_reported_not_reclaimed(self):
        linked, free = self.art(), self.art()
        os.link(os.path.join(self.cache, "artifacts", linked), os.path.join(self.tmp.name, "link"))
        self.entry("mine", "a", [linked])
        self.entry("mine", "b", [free])
        p = self.plan(0)
        self.assertEqual(p["delete_artifacts"], [free])
        self.assertEqual((p["hardlinked_artifacts"], p["skipped_hardlinked"]), (1, [linked]))

    def test_stale_entries_deleted_even_when_recent(self):
        a = self.art()
        e = self.entry("mine", "a", [a, "ffffffffffffffff.olean"], age_days=0)
        p = self.plan(10 ** 9)
        self.assertEqual(p["delete_outputs"], [e])
        self.assertEqual(p["delete_artifacts"], [a])

    def test_apply_and_refusal(self):
        a = self.art()
        e = self.entry("mine", "a", [a])
        keep = self.entry("dep", "z", [self.art()])
        args = ["--cache-dir", self.cache, "--package", "mine", "--max-gb", "0", "--apply"]
        with mock.patch.object(cache_gc, "lake_build_running", return_value=True):
            with self.assertRaises(SystemExit):
                cache_gc.main(args)
            self.assertTrue(os.path.exists(e))
            with redirect_stdout(io.StringIO()):
                cache_gc.main(args + ["--force"])
        self.assertFalse(os.path.exists(e))
        self.assertFalse(os.path.exists(os.path.join(self.cache, "artifacts", a)))
        self.assertTrue(os.path.exists(keep))

    def test_dry_run_changes_nothing(self):
        a = self.art()
        e = self.entry("mine", "a", [a])
        with redirect_stdout(io.StringIO()) as out:
            cache_gc.main(["--cache-dir", self.cache, "--package", "mine", "--max-gb", "0"])
        self.assertIn("dry run", out.getvalue())
        self.assertTrue(os.path.exists(e))

    def test_reading_does_not_touch_atime(self):
        a = self.art()
        e = self.entry("mine", "a", [a])
        before = os.stat(e).st_atime
        self.plan(0)
        self.assertEqual(os.stat(e).st_atime, before)


if __name__ == "__main__":
    unittest.main()
