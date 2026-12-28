"""Scenario refinement reports unsupported solver outcomes explicitly."""

from contextlib import nullcontext
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import Mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from stlmc.algorithms.two_step import TwoStepAlgorithm
from stlmc.constraints.constraints import BoolVal
from stlmc.exceptions import NotSupportedError
from stlmc.solver.common import SolverStatus
from stlmc.utils.print import Printer


class ScenarioErrorTest(unittest.TestCase):
    def setUp(self):
        self.scenario_solver = Mock()
        self.scenario_solver.conversion_scope.side_effect = lambda _: nullcontext()
        self.scenario_solver.check.return_value = SolverStatus.SAT
        self.scenario_solver.scenario_model.return_value = (object(), {}, set())
        self.core_solver = Mock()
        self.core_solver.conversion_scope.side_effect = lambda _: nullcontext()
        self.algorithm = TwoStepAlgorithm(
            scenario_solver_factory=Mock(return_value=self.scenario_solver),
            core_solver_factory=Mock(return_value=self.core_solver),
        )
        self.solver = Mock()
        self.solver.shared_formula_scope.side_effect = lambda _: nullcontext()

    def check(self, *, generalized):
        truth = BoolVal("True")
        model = SimpleNamespace(
            boolean_abstract={},
            mode_var_dict={},
            is_gen_reach_condition=lambda: False,
            make_range_consts=lambda _: (truth, {}),
        )
        self.algorithm.scenario_check(
            model=model, bound=0, tau_max=1, sub_formulas=set(),
            acc_model=[truth], acc_stl=[truth], acc_stl_time=[truth],
            model_f_k_final=truth, stl_final=truth, stl_time_order=truth,
            partition_const=truth, smt_solver=self.solver, printer=Printer(),
            solver_batch_size=1, is_generalized=generalized,
        )

    def test_core_solver_without_unsat_raises_not_supported(self):
        self.core_solver.check.return_value = SolverStatus.SAT
        with self.assertRaisesRegex(NotSupportedError, "cannot construct an unsatisfiable scenario core"):
            self.check(generalized=True)
        self.core_solver.check.assert_called_once_with()
        self.core_solver.unsat_core.assert_not_called()
        self.solver.submit.assert_not_called()

    def test_concrete_scenario_with_no_choices_raises_not_supported(self):
        with self.assertRaisesRegex(NotSupportedError, "cannot construct a concrete scenario without Boolean choices"):
            self.check(generalized=False)
        self.scenario_solver.scenario_model.assert_called_once_with()
        self.core_solver.check.assert_not_called()
        self.solver.submit.assert_not_called()


if __name__ == "__main__":
    unittest.main()
