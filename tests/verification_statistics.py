"""Verification reports constraint sizes only when requested."""

import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

MODEL = """bool a;
[0, 10] x;
{ mode: a; inv: x <= 1; flow: d/dt[x] = 1; jump: x = 1 => (and (not a') (x' = 4)); }
{ mode: (not a); inv: true; flow: d/dt[x] = -2; jump: }
init: a; x = 0;
goal: GOAL;
"""

CLI = """
import sys
from stlmc.constraints import analysis

def unexpected_size(*args, **kwargs):
    raise AssertionError("quiet verification traversed a query for statistics")

if "-verbose" not in sys.argv:
    analysis.size_of_tree = unexpected_size

from stlmc.cli.mc import main
raise SystemExit(main())
"""


@unittest.skipUnless(importlib.util.find_spec("z3"), "optional Z3 solver not installed")
class VerificationStatisticsTest(unittest.TestCase):
    def test_quiet_skips_sizing_and_verbose_preserves_bound_sizes(self):
        # Sizes captured on commit 4461a40 before statistics became opt-in.
        cases = (
            ("[][0,2] (x <= 5)", 1, 2, "satisfied up to bound 1", [168, 405], [159, 379]),
            ("reach (x = 4)", 1, 2, "reachable at bound 1", [108, 107], [152, 151]),
            ("reach (x = 4)", 0, 1, "reachable at bound 0", [108], [152]),
        )
        with tempfile.TemporaryDirectory() as directory:
            model = Path(directory) / "clock.model"
            for goal, bound, time_bound, status, one_step_sizes, two_step_sizes in cases:
                model.write_text(MODEL.replace("GOAL", goal), encoding="utf-8")
                for two_step, sizes in ((False, one_step_sizes), (True, two_step_sizes)):
                    for verbose in (False, True):
                        with self.subTest(goal=goal, bound=bound, two_step=two_step, verbose=verbose):
                            args = [
                                sys.executable, "-B", "-c", CLI, model.name,
                                "-solver", "z3", "-threshold", "0", "-bound", str(bound),
                                "-time-bound", str(time_bound),
                            ]
                            if two_step:
                                args.append("-two-step")
                            if verbose:
                                args.append("-verbose")
                            result = subprocess.run(
                                args, cwd=directory, capture_output=True, text=True, timeout=15,
                                env=dict(os.environ, PYTHONPATH=str(ROOT / "src"),
                                         STLMC_DISABLE_UPDATE_CHECK="1", OPENBLAS_NUM_THREADS="1"),
                            )
                            output = result.stdout + result.stderr
                            self.assertEqual(result.returncode, 0, output)
                            self.assertRegex(output, rf"status\s*:\s*{status}")
                            reported = [int(size) for size in re.findall(r"const-size=(\d+)", output)]
                            self.assertEqual(reported, sizes if verbose else [], output)

    def test_direct_z3_query_size_is_opt_in(self):
        from stlmc.constraints.analysis import size_of_tree
        from stlmc.constraints.constraints import Eq, Real, RealVal
        from stlmc.parser.config_visitor import ConfigVisitor
        from stlmc.solver.common import SolverStatus
        from stlmc.solver.z3 import Z3Solver

        config = ConfigVisitor().parse_from_file(str(ROOT / "src/stlmc/default.cfg"))
        solver = Z3Solver(config)
        query = Eq(Real("x"), RealVal("1"))
        job = solver.submit(query)
        quiet_result = job.result(timeout=5)
        job.completion_worker.join(timeout=5)
        self.assertIs(quiet_result.status, SolverStatus.SAT)
        self.assertEqual(quiet_result.size, 0)
        solver.collect_query_size = True
        measured_result = solver.solve(query, timeout=5)
        self.assertIs(measured_result.status, SolverStatus.SAT)
        self.assertEqual(measured_result.size, size_of_tree(query))


if __name__ == "__main__":
    unittest.main()
