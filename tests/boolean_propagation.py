"""State isolation and opaque nodes in Boolean constant propagation."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from stlmc.constraints.analysis import get_vars
from stlmc.constraints.boolean_propagation import BooleanConstantPropagator
from stlmc.constraints.constraints import (
    And, Bool, BoolVal, Eq, Forall, Gt, Implies, Integral, Neq, Not, Ode, Or, Real, RealVal,
)


class BooleanPropagationTest(unittest.TestCase):
    def test_assignments_do_not_leak_between_calls(self):
        propagator = BooleanConstantPropagator()
        flag, alternative = Bool("flag"), Bool("alternative")
        propagator.propagate(And([flag, alternative]))

        fresh = propagator.propagate(Or([flag, alternative]))
        self.assertIsInstance(fresh, Or)
        self.assertEqual(fresh.children, [flag, alternative])

    def test_shared_subtree_is_reduced_under_each_calls_assignments(self):
        propagator = BooleanConstantPropagator()
        flag, alternative = Bool("flag"), Bool("alternative")
        shared = Or([flag, alternative])

        for value in (False, True, False):
            with self.subTest(value=value):
                assignment = flag if value else Not(flag)
                result = propagator.propagate(And([assignment, shared, shared]))
                expected = {flag} if value else {flag, alternative}
                self.assertEqual(get_vars(result), expected)
        self.assertEqual(shared.children, [flag, alternative])

    def test_negation_folds_constants_and_preserves_reduced_operands(self):
        flag, other = Bool("flag"), Bool("other")
        propagator = BooleanConstantPropagator()
        for formula in (
                Eq(BoolVal("False"), Or([flag, BoolVal("False")])),
                Neq(And([flag, BoolVal("True")]), BoolVal("True")),
                Implies(Or([flag, BoolVal("False")]), BoolVal("False"))):
            result = propagator.propagate(formula)
            self.assertIsInstance(result, Not)
            self.assertIs(result.child, flag)
        result = propagator.propagate(Neq(BoolVal("True"), Or([BoolVal("True"), other])))
        self.assertIsInstance(result, BoolVal)
        self.assertEqual(result.value, "False")

    def test_false_antecedent_skips_deep_consequent(self):
        consequent = Bool("unused")
        for _ in range(sys.getrecursionlimit() + 1):
            consequent = Not(consequent)
        formula = Implies(BoolVal("False"), consequent)
        result = BooleanConstantPropagator().propagate(formula)
        self.assertIsInstance(result, BoolVal)
        self.assertEqual(result.value, "True")

    def test_arithmetic_and_flow_constraints_remain_opaque(self):
        flag = Bool("flag")
        start, end = Real("x_0_0"), Real("x_0_t")
        zero, one = RealVal("0"), RealVal("1")
        equality = Eq(start, zero, is_range=True)
        comparison = Gt(end, one)
        integral = Integral(0, [end], [start], Ode([start], [one]))
        body = Implies(flag, comparison)
        quantified = Forall(0, Real("tau_1"), Real("tau_0"), body, integral)

        result = BooleanConstantPropagator().propagate(
            And([flag, equality, comparison, integral, quantified])
        )
        remaining = set()
        pending = [result]
        while pending:
            node = pending.pop()
            if isinstance(node, And):
                pending.extend(node.children)
            else:
                remaining.add(id(node))
        self.assertTrue({id(equality), id(comparison), id(integral), id(quantified)} <= remaining)
        self.assertIs(quantified.const, body)
        self.assertIs(body.left, flag)


if __name__ == "__main__":
    unittest.main()
