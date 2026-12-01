"""Tests for compile_report.py on a synthetic gate log.

Run: python3 -m unittest tests.test_compile_report   (from the pipeline directory)
"""
import io
import json
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from datetime import datetime, timedelta, timezone

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "scripts", "pipeline"))
import compile_report  # noqa: E402


def rec(t, module, key, run, wait=0.0, exit=0, wt="/w/a", cls="worker"):
    return {"time": t.strftime("%Y-%m-%dT%H:%M:%SZ"), "worktree": wt, "class": cls, "module": module,
            "key": key, "run_s": run, "wait_s": wait, "exit": exit}


class TestReport(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        os.makedirs(os.path.join(self.tmp.name, "log"))
        now = datetime.now(timezone.utc).replace(microsecond=0)
        self.recs = [
            rec(now - timedelta(minutes=10), "A", "k1", 10, 1),
            rec(now - timedelta(minutes=9), "A", "k1", 12, 3, wt="/w/b"),     # duplicate of k1
            rec(now - timedelta(minutes=8), "B", "k2", 4, 0, exit=1, cls="low"),  # failed
            rec(now - timedelta(minutes=7), "C", "k3", 2, 6, cls="integrator"),
            rec(now - timedelta(hours=30), "Old", "k9", 99, 99),
        ]
        with open(os.path.join(self.tmp.name, "log", "x.jsonl"), "w") as f:
            f.write("\n".join(json.dumps(r) for r in self.recs) + "\nnot json\n")

    def run_cli(self, *args):
        buf = io.StringIO()
        with redirect_stdout(buf):
            compile_report.main(["--gate-dir", self.tmp.name, *args])
        return buf.getvalue()

    def test_window_and_numbers(self):
        s = json.loads(self.run_cli("--since", "2h", "--json"))
        self.assertEqual(s["compiles"], 4)
        self.assertEqual(s["unique_keys"], 3)
        self.assertEqual(s["unique_successful_keys"], 2)
        self.assertEqual(s["duplicate_ratio"], 2.0)          # 4 compiles / 2 successful keys
        self.assertEqual((s["run_s"], s["wait_s"]), (28, 10))
        self.assertAlmostEqual(s["wait_over_run"], 10 / 28, places=3)
        self.assertEqual((s["wait_p50_s"], s["wait_max_s"]), (2.0, 6.0))
        self.assertEqual(s["failed"], 1)
        self.assertEqual(s["by_class"]["low"]["failed"], 1)
        self.assertEqual(s["by_worktree"]["/w/a"]["compiles"], 3)
        self.assertEqual(s["top_modules"][0]["module"], "A")
        self.assertEqual(s["slowest"][0]["run_s"], 12)
        self.assertEqual(s["duplicates"], [{"module": "A", "count": 2, "worktrees": ["/w/a", "/w/b"],
                                            "wasted_run_s": 10}])

    def test_wider_window_includes_old(self):
        s = json.loads(self.run_cli("--since", "48h", "--json"))
        self.assertEqual(s["compiles"], 5)

    def test_date_range(self):
        day = (datetime.now(timezone.utc) - timedelta(hours=30)).strftime("%Y-%m-%d")
        s = json.loads(self.run_cli("--from", day, "--to", day, "--json"))
        self.assertEqual([m["module"] for m in s["top_modules"]], ["Old"])

    def test_text_output(self):
        text = self.run_cli("--since", "24h")
        for needle in ("duplicates ratio 2.0", "per class", "per worktree", "top modules",
                       "slowest single compiles", "duplicate compiles"):
            self.assertIn(needle, text)

    def test_empty(self):
        s = json.loads(self.run_cli("--since", "1s", "--json"))
        self.assertEqual((s["compiles"], s["duplicate_ratio"]), (0, None))


if __name__ == "__main__":
    unittest.main()
