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


if __name__ == "__main__":
    unittest.main()
