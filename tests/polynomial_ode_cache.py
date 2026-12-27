"""The polynomial ODE cache is exact and scoped to a single verification."""

import unittest
from unittest.mock import patch

from stlmc.constraints.constraints import Ode, Real, RealVal
from stlmc.constraints import translation
from stlmc.exceptions import NotSupportedError


class PolynomialODECacheTest(unittest.TestCase):
    def setUp(self):
        self.x, self.v = Real("x"), Real("v")
        self.elapsed = Real("elapsed")
        self.initial = [Real("x_initial"), Real("v_initial")]
        self.flow = Ode([self.x, self.v], [self.v, RealVal("-2")])

    def test_structurally_equal_inputs_reuse_exact_solution(self):
        import z3
        from stlmc.solver.z3 import z3Obj

        equivalent_flow = Ode(
            [Real("x"), Real("v")], [Real("v"), RealVal("-2")],
        )
        with patch.object(translation, "_solve_polynomial_ode",
                          wraps=translation._solve_polynomial_ode) as solve:
            with translation.polynomial_ode_solution_cache():
                first = translation.polynomial_ode_solution(
                    self.flow, self.elapsed, self.initial,
                )
                second = translation.polynomial_ode_solution(
                    equivalent_flow, Real("elapsed"), [Real(v.id) for v in self.initial],
                )
            self.assertEqual(solve.call_count, 1)

        self.assertEqual(repr(first), repr(second))
        clock = z3Obj(self.elapsed)
        x_initial, v_initial = [z3Obj(variable) for variable in self.initial]
        solver = z3.Solver()
        solver.add(z3.Or(
            z3Obj(second[0]) != x_initial + v_initial * clock - clock**2,
            z3Obj(second[1]) != v_initial - 2 * clock,
        ))
        self.assertEqual(solver.check(), z3.unsat)

    def test_changes_in_equations_initials_time_and_state_order_miss(self):
        x_initial, v_initial = self.initial
        changed_equations = Ode([self.x, self.v], [self.v, RealVal("-3")])
        reversed_states = Ode([self.v, self.x], [RealVal("-2"), self.v])
        with patch.object(translation, "_solve_polynomial_ode",
                          wraps=translation._solve_polynomial_ode) as solve:
            with translation.polynomial_ode_solution_cache():
                original = translation.polynomial_ode_solution(
                    self.flow, self.elapsed, self.initial,
                )
                for flow, elapsed, initial in (
                    (changed_equations, self.elapsed, self.initial),
                    (self.flow, self.elapsed, [Real("different_initial"), v_initial]),
                    (self.flow, self.elapsed, [v_initial, x_initial]),
                    (self.flow, Real("different_elapsed"), self.initial),
                    (reversed_states, self.elapsed, [v_initial, x_initial]),
                ):
                    with self.subTest(flow=flow, elapsed=elapsed, initial=initial):
                        changed = translation.polynomial_ode_solution(flow, elapsed, initial)
                        self.assertNotEqual(repr(changed), repr(original))
                self.assertEqual(repr(changed), repr(list(reversed(original))))
                self.assertEqual(solve.call_count, 6)

    def test_nested_and_exceptional_scope_exits_restore_previous_cache(self):
        def evaluate():
            return translation.polynomial_ode_solution(self.flow, self.elapsed, self.initial)

        with patch.object(translation, "_solve_polynomial_ode",
                          wraps=translation._solve_polynomial_ode) as solve:
            evaluate()
            evaluate()
            self.assertEqual(solve.call_count, 2)
            with translation.polynomial_ode_solution_cache():
                evaluate()
                self.assertEqual(solve.call_count, 3)
                with self.assertRaisesRegex(ValueError, "leave scope"):
                    with translation.polynomial_ode_solution_cache():
                        evaluate()
                        self.assertEqual(solve.call_count, 4)
                        raise ValueError("leave scope")
                evaluate()
                self.assertEqual(solve.call_count, 4)
            evaluate()
            self.assertEqual(solve.call_count, 5)
            with translation.polynomial_ode_solution_cache():
                evaluate()
                self.assertEqual(solve.call_count, 6)

    def test_solver_worker_reuses_solutions_only_within_one_goal(self):
        from unittest.mock import Mock
        from stlmc.encoding.model_checking import ModelCheckingAlgorithm
        from stlmc.solver.abstract_solver import ThreadWorker

        def encode():
            return translation.polynomial_ode_solution(self.flow, self.elapsed)

        def run(*args):
            result = encode()
            outputs = []
            worker = ThreadWorker()

            def check():
                try:
                    outputs.append(encode())
                finally:
                    worker.finish()

            worker.start(check)
            worker.wait(timeout=5)
            self.assertEqual(repr(outputs), repr([result]))
            result.clear()
            self.assertTrue(encode())

        engine = Mock()
        engine.run.side_effect = run
        algorithm = ModelCheckingAlgorithm(engine)
        with patch.object(translation, "_solve_polynomial_ode",
                          wraps=translation._solve_polynomial_ode) as solve:
            for goal in range(2):
                algorithm.run(None, goal, {}, None, None, None)
                self.assertEqual(solve.call_count, goal + 1)

    def test_unsupported_flow_is_not_cached(self):
        cyclic = Ode([self.x], [self.x])
        with patch.object(translation, "_solve_polynomial_ode",
                          wraps=translation._solve_polynomial_ode) as solve:
            with translation.polynomial_ode_solution_cache():
                for _ in range(2):
                    with self.assertRaisesRegex(NotSupportedError, "cyclic"):
                        translation.polynomial_ode_solution(cyclic, self.elapsed)
                self.assertEqual(solve.call_count, 2)


if __name__ == "__main__":
    unittest.main()
