import sys
import os
import subprocess
import unittest
from dataclasses import replace
from pathlib import Path


PROJECT_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROJECT_ROOT / "src"))

from stlmc.application.options import RunOptions
from stlmc.application.result import (
    AlgorithmResult, SearchStatus, interpret_algorithm_result,
)
from stlmc.constraints.constraints import (
    Bool, Int, IntVal, Real, RealVal,
)
from stlmc.constraints.substitution import substitution
from stlmc.objects.configuration import Configuration, Section
from stlmc.solver.abstract_solver import SolveResult, SolverStatus


def configuration(**overrides):
    values = {
        "solver": '"z3"', "bound": "3", "time-bound": "10",
        "time-horizon": '"time-bound"', "threshold": "0.01",
        "parallel-core": "2", "solver-batch-size": "4",
        "path-strategy": '"explicit"', "goal": '"all"',
        "two-step": '"true"', "concrete": '"false"',
        "parallel": '"true"', "visualize": '"false"',
        "verbose": '"false"', "reach": '"false"',
        "smt-preprocess": '"true"',
    }
    values.update(overrides)
    result = Configuration()
    common = Section()
    common.name = "common"
    common.arguments = values
    result.add_section(common)
    return result


class ApplicationBoundaryTest(unittest.TestCase):
    def test_ast_hashes_are_reproducible_in_fresh_processes(self):
        script = '''
import json
from stlmc.constraints.constraints import Real, Int, Bool, RealVal, IntVal, And, Gt
leaves = [Real('x'), Int('x'), Bool('x'), RealVal('1'), IntVal('1')]
formula = And([Gt(leaves[0], leaves[3]), Bool('p')])
print(json.dumps([list(map(hash, leaves)), hash(formula),
                  [(type(item).__name__, repr(item)) for item in set(leaves)]]))
'''
        env = dict(os.environ, PYTHONHASHSEED='0',
                   PYTHONPATH=str(PROJECT_ROOT / 'src'))
        outputs = [subprocess.check_output(
            [sys.executable, '-c', script], env=env, text=True, timeout=10)
            for _ in range(3)]
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[0], outputs[2])

    def test_ast_leaf_identity_includes_declared_type(self):
        real = Real("value")
        integer = Int("value")
        boolean = Bool("value")

        self.assertNotEqual(real, integer)
        self.assertNotEqual(real, boolean)
        self.assertEqual(len({real, integer, boolean}), 3)
        self.assertEqual(real, Real("value"))
        self.assertEqual(hash(real), hash(Real("value")))
        self.assertEqual(hash(RealVal("1")), hash(RealVal("1")))
        self.assertNotEqual(RealVal("1"), IntVal("1"))
        self.assertIs(substitution(integer, {real: RealVal("2")}), integer)

    def test_configuration_is_typed_once_at_application_boundary(self):
        options = RunOptions.from_configuration(configuration())
        self.assertEqual(options.bound, 3)
        self.assertEqual(options.time_horizon, 10.0)
        self.assertTrue(options.parallel)
        self.assertEqual(options.goal_labels, ())
        self.assertFalse(options.use_unary_bounded_temporal_form)

    def test_equivalent_encoding_can_be_selected_internally(self):
        options = RunOptions.from_configuration(configuration())
        equivalent = replace(options, use_unary_bounded_temporal_form=True)
        self.assertTrue(equivalent.use_unary_bounded_temporal_form)

    def test_search_result_has_property_independent_meaning(self):
        result = AlgorithmResult(
            SearchStatus.WITNESS_FOUND, 0.1, 2, {"x": 1}, "False"
        )
        self.assertEqual(interpret_algorithm_result(result, False).status, "violated")
        self.assertEqual(interpret_algorithm_result(result, True).status, "reachable")
        self.assertEqual(tuple(result)[0], "False")
        self.assertEqual(result[0], "False")
        self.assertEqual(result[-1], {"x": 1})
        self.assertEqual(len(result), 4)

    def test_delta_candidate_is_not_an_exact_witness(self):
        result = AlgorithmResult(
            SearchStatus.CANDIDATE_FOUND, 0.1, 2, {"x": 1}, "Unknown",
            delta="0.001",
        )
        for reachability, label in (
            (False, "counterexample candidate"),
            (True, "reachability candidate"),
        ):
            with self.subTest(reachability=reachability):
                outcome = interpret_algorithm_result(result, reachability)
                self.assertEqual(outcome.status, label)
                self.assertTrue(outcome.has_candidate)
                self.assertFalse(outcome.has_witness)
        self.assertEqual(result.delta, "0.001")
        self.assertEqual(tuple(result), ("Unknown", 0.1, 2, {"x": 1}))

    def test_solver_result_exposes_typed_status_compatibly(self):
        self.assertIs(SolveResult("False", None).status, SolverStatus.SAT)
        self.assertIs(SolveResult("True", None).status, SolverStatus.UNSAT)
        self.assertIs(SolveResult("Unknown", None).status, SolverStatus.UNKNOWN)
        typed = SolveResult(SolverStatus.SAT, None)
        self.assertEqual(typed.result, "False")


if __name__ == "__main__":
    unittest.main()
