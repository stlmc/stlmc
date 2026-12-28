"""Inspect submitted two-step queries with and without abstraction slicing."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parent.parent
MODEL = """[0, 3] x;
{ mode: true; inv: x <= 3; flow: d/dt[x] = 1; jump: }
init: x = 0;
goal: GOAL;
"""

PROBE = """
import os
from stlmc.algorithms.two_step import TwoStepAlgorithm
from stlmc.cli.mc import main
from stlmc.constraints.analysis import get_vars
from stlmc.constraints.constraints import And, Bool, Eq, Forall, Integral, Or
from stlmc.solver.z3 import Z3Solver

unused = Bool("unusedFlowDefinition")
check = TwoStepAlgorithm.scenario_check
submit = Z3Solver.submit
audited = 0
preprocess = os.environ["PREPROCESS"] == "1"

def with_unused_definition(self, *args, **kwargs):
    definitions = kwargs["active_abstraction"]
    integral = next((item for item in definitions.values() if isinstance(item, Integral)), None)
    if integral is not None:
        # A same-mode definition survives concrete mode filtering but no
        # scenario or shared formula refers to this extra flag.
        kwargs["active_abstraction"] = {**definitions, unused: integral}
    return check(self, *args, **kwargs)

def audit(self, formula, *args, **kwargs):
    global audited
    pending = [formula]
    links = set()
    while pending:
        item = pending.pop()
        if isinstance(item, (And, Or)):
            pending.extend(item.children)
        elif isinstance(item, Eq) and isinstance(item.left, Bool):
            if isinstance(item.right, (Integral, Forall)):
                links.add(item.left)
    if preprocess:
        assert unused not in get_vars(formula), formula
    else:
        assert unused in links, links
        assert any(flag.id.startswith("newIntegral_") for flag in links), links
        assert any(flag.id.startswith("invAtomicID_") for flag in links), links
    audited += 1
    return submit(self, formula, *args, **kwargs)

TwoStepAlgorithm.scenario_check = with_unused_definition
Z3Solver.submit = audit
code = main()
assert audited > 0, "expected at least one concrete query"
raise SystemExit(code)
"""


class ScenarioPreprocessingTest(unittest.TestCase):
    def test_reach_timing_proposal_keeps_segment_ranges(self):
        from types import SimpleNamespace
        from unittest.mock import Mock, patch
        from stlmc.algorithms.two_step import TwoStepAlgorithm
        from stlmc.constraints.constraints import Eq, Real, RealVal
        from stlmc.objects.goal import ReachGoal
        from stlmc.parser.model_visitor import ModelVisitor
        from stlmc.solver.z3 import Z3IncrementalSolver

        for preprocess in (False, True):
            with self.subTest(preprocess=preprocess):
                model = ModelVisitor().parse_text(MODEL.replace("GOAL", "true"))[0]
                options = SimpleNamespace(
                    solver="dreal", time_horizon=2, time_bound=2, bound=1, threshold=0,
                    parallel=False, parallel_core=1, solver_batch_size=1,
                    concrete=False, smt_preprocess=preprocess,
                )
                algorithm = TwoStepAlgorithm(
                    scenario_solver_factory=Z3IncrementalSolver, core_solver_factory=Z3IncrementalSolver,
                    options=options,
                )
                goal = ReachGoal(Eq(Real("x"), RealVal("1")))
                # Stop at the proposal so this test needs no native dReal installation.
                with patch.object(Z3IncrementalSolver, "propose_reach_times",
                                  side_effect=StopIteration) as propose:
                    with self.assertRaises(StopIteration):
                        algorithm.run(model, goal, {}, None, None, Mock())
                depth, _, formula = propose.call_args.args
                self.assertEqual(depth, 1)
                for segment in range(depth + 1):
                    self.assertIn(repr(model.make_range_consts(segment)[0]), repr(formula))

    def test_preprocessing_slices_links_and_preserves_status(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "clock.model"
            for goal, status in (("reach (x = 1)", "reachable at bound 1"),
                                 ("[][0,2] (x <= 0)", "violated at bound 0")):
                path.write_text(MODEL.replace("GOAL", goal))
                for concrete in (False, True):
                    for preprocess in (False, True):
                        with self.subTest(goal=goal, concrete=concrete, preprocess=preprocess):
                            args = [
                                sys.executable, "-B", "-c", PROBE, str(path), "-two-step",
                                "-solver", "z3", "-threshold", "0", "-bound", "1",
                                "-time-bound", "2",
                            ]
                            if concrete:
                                args.append("-concrete")
                            if preprocess:
                                args.append("-smt-preprocess")
                            result = subprocess.run(
                                args, cwd=directory, capture_output=True, text=True, timeout=15,
                                env=dict(os.environ, PYTHONPATH=str(ROOT / "src"),
                                         STLMC_DISABLE_UPDATE_CHECK="1", OPENBLAS_NUM_THREADS="1",
                                         PREPROCESS=str(int(preprocess))),
                            )
                            output = result.stdout + result.stderr
                            self.assertEqual(result.returncode, 0, output)
                            self.assertRegex(output, rf"status\s*:\s*{status}")


if __name__ == "__main__":
    unittest.main()
