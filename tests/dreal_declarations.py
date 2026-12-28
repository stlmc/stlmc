"""Preserve the legacy declaration traversal's order and object selection."""

from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from stlmc.constraints.analysis import get_vars
from stlmc.constraints.constraints import (
    And, Bool, BoolVal, Eq, Forall, Geq, Gt, Implies, Integral, Leq, Lt, Not,
    Ode, Or, Real, RealVal,
)
from stlmc.constraints.encoding_helpers import clause
from stlmc.solver.dreal.declarations import SharedDeclarations, declaration_inputs
from stlmc.solver.dreal.solver import dRealSolver


class DrealDeclarationInputsTest(unittest.TestCase):
    def assert_legacy_inputs(self, formula, shared=None):
        variables, ranges = declaration_inputs(formula, shared)
        expected_ranges = [
            atom for atom in clause(formula)
            if isinstance(atom, (Eq, Lt, Leq, Gt, Geq)) and atom.is_range
        ]
        # Formula equality builds another constraint. Compare identities so
        # equal-looking terms cannot hide changed ordering or representatives.
        self.assertEqual([id(var) for var in variables], [id(var) for var in get_vars(formula)])
        self.assertEqual([id(atom) for atom in ranges], [id(atom) for atom in expected_ranges])
        return {id(var) for var in variables}, {id(atom) for atom in ranges}

    def test_shared_subtrees_and_flow_nodes_keep_legacy_traversal(self):
        start, end, hidden = Real("x_0_0"), Real("x_0_t"), Real("hidden")
        zero, one = RealVal("0"), RealVal("1")
        integral = Integral(0, [end], [start], Ode([start], [one]))
        embedded = Integral(1, [hidden], [start], Ode([start], [one]))
        body = Gt(Real("inside"), zero, is_range=True)
        quantified = Forall(1, Real("tau_1"), Real("tau_0"), body, embedded)
        numeric_eq = Eq(start, zero, is_range=True)
        boolean_eq = Eq(Bool("flag"), BoolVal("True"), is_range=True)
        shared = Or([Leq(end, one, is_range=True), Implies(boolean_eq, numeric_eq)])
        bounds = [Geq(Real(f"p_{index}"), zero, is_range=True) for index in range(20)]
        formula = And([Not(shared), integral, quantified, *bounds, shared])

        variables, ranges = self.assert_legacy_inputs(formula)
        self.assertTrue({id(integral), id(start), id(end), id(body.left)} <= variables)
        self.assertTrue({id(embedded), id(hidden), id(quantified.start_tau)}.isdisjoint(variables))
        self.assertIn(id(numeric_eq), ranges)
        self.assertTrue({id(body), id(boolean_eq)}.isdisjoint(ranges))

    def test_equal_hash_range_leaves_keep_first_representative(self):
        x, zero = Real("x"), RealVal("0")
        marked = Lt(x, zero, is_range=True)
        unmarked = Lt(x, zero)
        self.assertEqual(hash(marked), hash(unmarked))
        for first, second in ((marked, unmarked), (unmarked, marked)):
            with self.subTest(first_is_range=first.is_range):
                _, ranges = self.assert_legacy_inputs(And([first, Or([second, first])]))
                self.assertEqual(ranges, {id(marked)} if first.is_range else set())

    def test_only_identical_first_conjunct_is_reused(self):
        x, zero = Real("x"), RealVal("0")
        prefix = And([Lt(x, zero)])
        marked = Lt(x, zero, is_range=True)
        with patch("stlmc.solver.dreal.declarations.get_vars", wraps=get_vars) as variables, \
                patch("stlmc.solver.dreal.declarations.clause", wraps=clause) as atoms:
            shared = SharedDeclarations(prefix)
            self.assertFalse(variables.called or atoms.called)
            for index in range(3):
                candidate = And([marked, Eq(Real(f"tau_{index}"), zero)])
                _, ranges = self.assert_legacy_inputs(And([prefix, candidate]), shared)
                self.assertFalse(ranges)
            for traversal in (variables, atoms):
                self.assertEqual(sum(call.args[0] is prefix for call in traversal.call_args_list), 1)
            replacement = And([marked])
            _, ranges = self.assert_legacy_inputs(And([replacement, prefix]), shared)
            self.assertEqual(ranges, {id(marked)})

    def test_scope_releases_declarations_on_error(self):
        solver = dRealSolver()
        prefix = And([Leq(Real("x_0_0"), RealVal("5"), is_range=True)])
        formula = And([prefix, Eq(Real("tau_1"), RealVal("1"))])
        expected = solver.get_declared_variables(formula, 1, 4)
        with self.assertRaisesRegex(RuntimeError, "stop"):
            with solver.shared_formula_scope(prefix):
                self.assertEqual(solver.get_declared_variables(formula, 1, 4), expected)
                raise RuntimeError("stop")
        prefix.children.append(Eq(Real("tau_2"), RealVal("2")))
        updated = dRealSolver().get_declared_variables(formula, 1, 4)
        self.assertNotEqual(expected, updated)
        self.assertEqual(solver.get_declared_variables(formula, 1, 4), updated)
        with solver.shared_formula_scope(prefix):
            self.assertEqual(solver.get_declared_variables(formula, 1, 4), updated)

    def test_recomputes_inputs_after_mutation(self):
        first = Geq(Real("first"), RealVal("0"), is_range=True)
        second = Gt(Real("second"), RealVal("1"), is_range=True)
        children = [first]
        formula = And(children)
        self.assertEqual(self.assert_legacy_inputs(formula), ({id(first.left)}, {id(first)}))

        first.is_range = False
        children.append(second)
        self.assertEqual(self.assert_legacy_inputs(formula),
                         ({id(first.left), id(second.left)}, {id(second)}))


if __name__ == "__main__":
    unittest.main()
