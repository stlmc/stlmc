"""Mode-dependent rates prune impossible scenarios and preserve reset witnesses."""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parent.parent
MODEL = """bool a;
[0, 10] x;
{ mode: a; inv: x <= 1; flow: d/dt[x] = 1; jump: x = 1 => (and (not a') (x' = 4)); }
{ mode: (not a); inv: true; flow: d/dt[x] = -2; jump: }
init: a; x = 0;
goal: GOAL;
"""

CLOCK = """[0, 3] x;
{ mode: true; inv: (and (x >= 0) (x <= 3)); flow: d/dt[x] = 1; jump: true => (x' = x); }
init: x = 0;
goal: GOAL;
"""

PROBE = """
import os
from stlmc.algorithms import two_step
from stlmc.cli.mc import main
from stlmc.solver.z3 import Z3Solver

calls = []
submit = Z3Solver.submit

def count(self, *args, **kwargs):
    calls.append(1)
    return submit(self, *args, **kwargs)

Z3Solver.submit = count
if os.environ["RATES_ENABLED"] == "0":
    two_step.RateEncoding = lambda *_: None

code = main()
print("CONCRETE_CALLS=" + str(len(calls)))
raise SystemExit(code)
"""


class MixedRateIntegrationTest(unittest.TestCase):
    def run_goal(self, goal, strategy, rates_enabled=True, model=MODEL, bound=2, horizon=2):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "mixed.model"
            path.write_text(model.replace("GOAL", goal))
            result = subprocess.run(
                [sys.executable, "-B", "-c", PROBE, str(path), "-two-step",
                 "-path-strategy", strategy, "-solver", "z3", "-threshold", "0",
                 "-bound", str(bound), "-time-bound", str(horizon)],
                cwd=directory, capture_output=True, text=True, timeout=20,
                env=dict(os.environ, PYTHONPATH=str(ROOT / "src"),
                         STLMC_DISABLE_UPDATE_CHECK="1", OPENBLAS_NUM_THREADS="1",
                         RATES_ENABLED=str(int(rates_enabled))),
            )
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        match = re.search(r"^CONCRETE_CALLS=(\d+)$", result.stdout, re.MULTILINE)
        self.assertIsNotNone(match, output)
        return output, int(match[1])

    def test_impossible_scenarios_are_pruned_before_concrete_solving(self):
        cases = (
            (CLOCK, "reach (x > 2)", 1, "unreachable"),
            (MODEL, "reach (x > 5)", 2, "unreachable"),
            (MODEL, "[][0,2] (x <= 5)", 2, "satisfied"),
        )
        for strategy in ("symbolic", "explicit"):
            for model, goal, bound, status in cases:
                with self.subTest(strategy=strategy, goal=goal):
                    for enabled in (False, True):
                        output, calls = self.run_goal(goal, strategy, enabled, model, bound, bound)
                        self.assertIn(f"{status} up to bound {bound}", output)
                        if enabled:
                            self.assertEqual(calls, 0, output)
                        else:
                            self.assertGreater(calls, 0, output)

    def test_deadline_reset_does_not_require_an_outgoing_flow(self):
        for strategy in ("symbolic", "explicit"):
            with self.subTest(strategy=strategy):
                output, _ = self.run_goal("reach (x = 4)", strategy, bound=0, horizon=1)
                self.assertRegex(output, r"status\s*:\s*reachable at bound 0")

    def test_reach_and_stl_witnesses_survive_the_reset(self):
        for strategy in ("symbolic", "explicit"):
            for goal, status in (("reach (x = 3)", "reachable at bound 2"),
                                 ("[][0,2] (x <= 3)", "violated at bound 2")):
                with self.subTest(strategy=strategy, goal=goal):
                    output, calls = self.run_goal(goal, strategy)
                    self.assertRegex(output, rf"status\s*:\s*{status}")
                    self.assertGreater(calls, 0, output)


if __name__ == "__main__":
    unittest.main()
