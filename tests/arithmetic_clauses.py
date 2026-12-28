"""Regression tests for per-check arithmetic clause selection."""

from collections import Counter
from pathlib import Path
import sys
import unittest
from unittest.mock import Mock, call, patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from stlmc.algorithms import arithmetic_clauses
from stlmc.constraints.constraints import Bool, BoolVal, Eq, Gt, Real, RealVal


class ArithmeticClausePlanTest(unittest.TestCase):
    def setUp(self):
        self.x, self.y = Real("x"), Real("y")
        self.first = Gt(self.y, RealVal("1"))
        self.second = Gt(self.x, RealVal("0"))
        self.flag = Bool("flag")
        self.true, self.false = BoolVal("True"), BoolVal("False")

    def assert_literals(self, literals, expected):
        self.assertTrue(all(isinstance(literal, Eq) for literal in literals))
        self.assertEqual(len(literals), len(expected))
        for literal, (atom, value) in zip(literals, expected):
            self.assertIs(literal.left, atom)
            self.assertEqual(literal.right, value)

    def test_reuses_eligibility_but_evaluates_each_model_in_clause_order(self):
        with patch.object(arithmetic_clauses, "get_vars", wraps=arithmetic_clauses.get_vars) as variables:
            plan = arithmetic_clauses.ArithmeticClausePlan(iter([self.first, self.flag, self.second]))
            variables.assert_not_called()
            first_model = Mock()
            first_model.eval.side_effect = [self.true, self.false]
            second_model = Mock()
            second_model.eval.side_effect = [self.false, self.true]
            numeric = {self.x, self.y}

            self.assert_literals(plan.evaluate(numeric, first_model),
                                 [(self.first, self.true), (self.second, self.false)])
            self.assert_literals(plan.evaluate(numeric, second_model),
                                 [(self.first, self.false), (self.second, self.true)])
            self.assertEqual(first_model.eval.call_args_list, [call(self.first), call(self.second)])
            self.assertEqual(second_model.eval.call_args_list, [call(self.first), call(self.second)])

            numeric.remove(self.x)
            first_model.eval.side_effect = None
            first_model.eval.return_value = self.true
            self.assert_literals(plan.evaluate(numeric, first_model), [(self.first, self.true)])
            numeric.remove(self.y)
            numeric.add(self.x)
            self.assert_literals(plan.evaluate(numeric, first_model), [(self.second, self.true)])
            numeric.clear()
            self.assert_literals(plan.evaluate(numeric, first_model), [])
            self.assertEqual(first_model.eval.call_args_list,
                             [call(self.first), call(self.second), call(self.first), call(self.second)])
            variable_calls = Counter(args[0] for args, _ in variables.call_args_list)
            self.assertEqual(variable_calls[self.first], 1)
            self.assertEqual(variable_calls[self.second], 1)
            self.assertLessEqual(variable_calls[self.flag], 1)

    def test_plans_with_the_same_numeric_variables_select_their_own_clauses(self):
        first_plan = arithmetic_clauses.ArithmeticClausePlan([self.first])
        second_plan = arithmetic_clauses.ArithmeticClausePlan([self.second])
        model = Mock()
        model.eval.return_value = self.true
        numeric = {self.x, self.y}

        self.assert_literals(first_plan.evaluate(numeric, model), [(self.first, self.true)])
        self.assert_literals(second_plan.evaluate(numeric, model), [(self.second, self.true)])
        self.assert_literals(first_plan.evaluate(numeric, model), [(self.first, self.true)])


if __name__ == "__main__":
    unittest.main()
