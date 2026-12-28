"""Segment equations and isolation of the reach timing proposal."""

import unittest
from types import SimpleNamespace
from unittest.mock import Mock

import z3

from stlmc.algorithms.two_step import TwoStepAlgorithm
from stlmc.constraints.analysis import get_vars
from stlmc.constraints.constraints import BoolVal, Ode, Real, RealVal
from stlmc.encoding.rate import RateEncoding
from stlmc.objects.goal import ReachGoal, StlGoal
from stlmc.parser.model_visitor import ModelVisitor
from stlmc.solver.z3 import Z3IncrementalSolver, z3Obj


class RateEncodingTest(unittest.TestCase):
    def test_common_rate_including_zero_duration(self):
        flow = Ode([Real("x")], [RealVal("-2")])
        rates = RateEncoding([{"flow": flow}], {})
        facts = z3Obj(rates.segment_constraints(1))
        for end, final, expected in ((3, 7, z3.sat), (3, 8, z3.unsat), (4, 5, z3.sat)):
            with self.subTest(end=end, final=final):
                solver = z3.Solver()
                solver.add(facts, z3.Real("tau_1") == 3, z3.Real("tau_2") == end,
                           z3.Real("x_1_0") == 7, z3.Real("x_1_t") == final)
                self.assertEqual(solver.check(), expected)

    def test_only_selected_mode_constrains_the_segment(self):
        x, y = Real("x"), Real("y")
        rates = RateEncoding([
            {"flow": Ode([x, y], [RealVal("1"), RealVal("2")])},
            {"flow": Ode([x, y], [RealVal("-1"), RealVal("2")])},
            {"flow": Ode([x, y], [y, RealVal("2")])},
        ], {})
        solver = z3.Solver()
        solver.add(z3Obj(rates.segment_constraints(0)),
                   z3.Real("tau_0") == 0, z3.Real("tau_1") == 2,
                   z3.Real("x_0_0") == 0, z3.Real("y_0_0") == 0)
        mode, end = z3.Reals("currentMode_0 x_0_t")
        for index, expected in enumerate((2, -2, 17)):
            with self.subTest(mode=index):
                self.assertEqual(solver.check(mode == index, end == expected), z3.sat)
                self.assertEqual(solver.check(mode == index, z3.Real("y_0_t") != 4), z3.unsat)
                if index < 2:
                    self.assertEqual(solver.check(mode == index, end != expected), z3.unsat)

    def test_only_generalized_reach_with_common_rates_gets_timing_context(self):
        source = """[0, 10] x;
[0, 10] y;
{ mode: true; inv: true; flow: d/dt[x] = 1; d/dt[y] = 2; jump: }
{ mode: true; inv: true; flow: d/dt[x] = -1; d/dt[y] = RATE; jump: }
init: x = 0; y = 0;
goal: true;
"""
        for goal_type, rate, concrete, enabled in (
            (ReachGoal, "2", False, True),
            (ReachGoal, "3", False, False),
            (ReachGoal, "2", True, False),
            (StlGoal, "2", False, False),
        ):
            with self.subTest(goal=goal_type, rate=rate, concrete=concrete):
                model = ModelVisitor().parse_text(source.replace("RATE", rate))[0]
                options = SimpleNamespace(
                    solver="dreal", time_horizon=2, time_bound=2, bound=0,
                    threshold=0, parallel=False, parallel_core=1, solver_batch_size=1,
                    concrete=concrete, smt_preprocess=False, use_unary_bounded_temporal_form=False,
                )
                algorithm = TwoStepAlgorithm(
                    scenario_solver_factory=Z3IncrementalSolver, core_solver_factory=Z3IncrementalSolver,
                    options=options,
                )
                # Inspect the actual inputs before submitting any native solver job.
                algorithm.scenario_check = Mock(side_effect=StopIteration)
                with self.assertRaises(StopIteration):
                    algorithm.run(model, goal_type(BoolVal("True")), {}, None, None, None)
                timing = algorithm.scenario_check.call_args.kwargs["timing_context"]
                self.assertEqual(timing is not None, enabled)
                if enabled:
                    ids = {var.id for var in get_vars(timing[1])}
                    self.assertIn("y_0_t", ids)
                    self.assertNotIn("x_0_t", ids)
                    self.assertNotIn("currentMode_0", ids)
