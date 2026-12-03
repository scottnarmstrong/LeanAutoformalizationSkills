import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PIPE = Path(__file__).resolve().parents[2] / "scripts" / "pipeline"
sys.path.insert(0, str(PIPE))
import prover_limit as P  # noqa: E402

CFG = {"levels": [{"provers": 22, "max_wait_p90_s": 10, "max_wait_over_run": 0.5, "max_load_per_core": 1.2},
                  {"provers": 18, "max_wait_p90_s": 20, "max_wait_over_run": 0.8, "max_load_per_core": 1.5}],
       "floor": 14}


class ProverLimit(unittest.TestCase):
    def test_levels(self):
        n = {"compiles": 100}
        self.assertEqual(P.limit(CFG, {**n, "wait_p90_s": 0.02, "wait_over_run": 0.07}, 0.9), 22)
        self.assertEqual(P.limit(CFG, {**n, "wait_p90_s": 15, "wait_over_run": 0.07}, 0.9), 18)
        self.assertEqual(P.limit(CFG, {**n, "wait_p90_s": 0, "wait_over_run": 0}, 1.4), 18)
        self.assertEqual(P.limit(CFG, {**n, "wait_p90_s": 30, "wait_over_run": 0.1}, 0.5), 14)
        self.assertEqual(P.limit(CFG, None, 0.1), 14)

    def test_empty_window_fails_low(self):
        # no gate log, or too few compiles to measure anything: the floor, not the top level
        self.assertEqual(P.limit(CFG, {"wait_p90_s": None, "wait_over_run": None}, 0.5), 14)
        self.assertEqual(P.limit(CFG, {"compiles": 3, "wait_p90_s": 0, "wait_over_run": 0}, 0.5), 14)
        self.assertEqual(P.limit({**CFG, "min_compiles": 2},
                                 {"compiles": 3, "wait_p90_s": 0, "wait_over_run": 0}, 0.5), 22)

    def test_cli_fails_low_on_bad_report(self):
        with tempfile.TemporaryDirectory() as d:
            cfg = os.path.join(d, "limits.json")
            Path(cfg).write_text(json.dumps(CFG))
            run = lambda stdin, *extra: subprocess.run(
                [sys.executable, "-B", str(PIPE / "prover_limit.py"), "--config", cfg, "--load", "0.5", *extra],
                input=stdin, capture_output=True, text=True).stdout.strip()
            self.assertEqual(run("not json"), "14")
            self.assertEqual(run(json.dumps({"compiles": 50, "wait_p90_s": 1, "wait_over_run": 0.1})), "22")
            self.assertEqual(run(json.dumps({"compiles": 0})), "14")


    def test_memory_bounds(self):
        cfg = {"levels": [{**CFG["levels"][0], "max_memory_used": 0.8, "max_memory_pressure": 5},
                          {**CFG["levels"][1], "max_memory_used": 0.9, "max_memory_pressure": 20}],
               "floor": 8}
        n = {"compiles": 100, "wait_p90_s": 0, "wait_over_run": 0}
        self.assertEqual(P.limit(cfg, n, 0.5, {"used": 0.5, "pressure": 0.0}), 22)
        self.assertEqual(P.limit(cfg, n, 0.5, {"used": 0.85, "pressure": 1.0}), 18)
        # a per-user limit full, tasks stalled most of the time
        self.assertEqual(P.limit(cfg, n, 0.5, {"used": 1.07, "pressure": 88.0}), 8)
        # memory asked for but not measurable: fail low
        self.assertEqual(P.limit(cfg, n, 0.5, None), 8)
        # levels without memory keys ignore memory
        self.assertEqual(P.limit(CFG, n, 0.5, None), 22)

    def test_memory_reads_a_cgroup(self):
        with tempfile.TemporaryDirectory() as d:
            parent, child = Path(d, "user.slice"), Path(d, "user.slice", "session.scope")
            child.mkdir(parents=True)
            for c in (parent, child):
                Path(c, "cgroup.controllers").write_text("memory\n")
                Path(c, "memory.max").write_text("max\n")
            Path(child, "memory.high").write_text("max\n")
            Path(child, "memory.stat").write_text("anon 17179869184\nfile 1048576\n")
            Path(child, "memory.pressure").write_text(
                "some avg10=97.84 avg60=94.17 avg300=90.72 total=1\nfull avg10=88.72 avg60=83.29 avg300=75.36 total=1\n")
            self.assertIsNone(P.memory(str(child)))               # no finite limit anywhere: not measurable
            Path(parent, "memory.high").write_text("34359738368\n")
            m = P.memory(str(child))                               # the parent's limit binds the child
            self.assertAlmostEqual(m["used"], 0.5)                 # anon only, not the page cache
            self.assertAlmostEqual(m["pressure"], 83.29)
            Path(child, "memory.max").write_text("17179869184\n")
            self.assertAlmostEqual(P.memory(str(child))["used"], 1.0)   # the tightest limit wins
        self.assertIsNone(P.memory("/nonexistent"))

if __name__ == "__main__":
    unittest.main()
