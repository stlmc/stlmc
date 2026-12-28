"""Scoped reuse of native Z3 terms during scenario refinement."""

from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from stlmc.constraints.constraints import And, Bool, BoolVal, Eq, Gt, Not, Real, RealVal
from stlmc.exceptions import NotSupportedError
from stlmc.solver.common import SolverStatus
from stlmc.solver.z3 import Z3Converter, Z3IncrementalSolver, z3Obj


class Z3ConversionCacheTest(unittest.TestCase):
    def setUp(self):
        self.x = Real("x")
        self.atom = Gt(self.x, RealVal("0"))

    def test_reuses_only_registered_atoms_and_their_polarities(self):
        converter = Z3Converter()
        other = Z3Converter()
        equivalent = Gt(self.x, RealVal("0"))
        with converter.conversion_scope(iter([self.atom])), other.conversion_scope([self.atom]):
            atom = converter.convert(self.atom)
            self.assertIs(atom, converter.convert(self.atom))
            self.assertIsNot(atom, other.convert(self.atom))
            self.assertIsNot(converter.convert(equivalent), converter.convert(equivalent))
            positive = converter.convert(Eq(self.atom, BoolVal("True")))
            negative = converter.convert(Eq(self.atom, BoolVal("False")))
            self.assertIs(positive, converter.convert(Eq(self.atom, BoolVal("True"))))
            self.assertIs(negative, converter.convert(Eq(self.atom, BoolVal("False"))))
            self.assertFalse(positive.eq(negative))
            with self.assertRaises(NotSupportedError):
                converter.convert(Eq(self.atom, BoolVal(None)))
            self.assertIsNot(converter.convert(Eq(equivalent, BoolVal("True"))),
                             converter.convert(Eq(equivalent, BoolVal("True"))))

    def test_nested_scope_restores_outer_terms_and_releases_inner_ones(self):
        converter = Z3Converter()
        with converter.conversion_scope([self.atom]):
            outer = converter.convert(self.atom)
            with converter.conversion_scope([self.atom]):
                self.assertIsNot(outer, converter.convert(self.atom))
            self.assertIs(outer, converter.convert(self.atom))
        self.atom.right = RealVal("5")
        with converter.conversion_scope([self.atom]):
            self.assertFalse(outer.eq(converter.convert(self.atom)))

    def test_exception_discards_cached_terms(self):
        converter = Z3Converter()
        flag = Eq(Bool("flag"), BoolVal("True"))
        with self.assertRaisesRegex(RuntimeError, "abort"):
            with converter.conversion_scope([self.atom]):
                before = converter.convert(self.atom)
                before_flag = converter.convert(flag)
                raise RuntimeError("abort")
        self.assertIsNot(before, converter.convert(self.atom))
        self.assertIsNot(converter.convert(self.atom), converter.convert(self.atom))
        with converter.conversion_scope([self.atom]):
            after = converter.convert(self.atom)
            self.assertIsNot(before, after)
            self.assertIs(after, converter.convert(self.atom))
            self.assertIsNot(before_flag, converter.convert(flag))

    def test_boolean_assignments_reuse_terms_by_symbol_and_polarity(self):
        converter = Z3Converter()
        with converter.conversion_scope([]):
            positive = converter.convert(Eq(Bool("flag"), BoolVal("True")))
            negative = converter.convert(Eq(Bool("flag"), BoolVal("False")))
            self.assertIs(positive, converter.convert(Eq(Bool("flag"), BoolVal("True"))))
            self.assertIs(negative, converter.convert(Eq(Bool("flag"), BoolVal("False"))))
            self.assertTrue(negative.eq(z3Obj(Eq(Bool("flag"), BoolVal("False")))))
            self.assertFalse(positive.eq(negative))
            self.assertFalse(positive.eq(converter.convert(Eq(Bool("other"), BoolVal("True")))))
            with self.assertRaises(NotSupportedError):
                converter.convert(Eq(Bool("flag"), BoolVal(None)))
        self.assertIsNot(positive, converter.convert(Eq(Bool("flag"), BoolVal("True"))))

    def test_blocking_cubes_reuse_cached_children_and_keep_native_shape(self):
        converter = Z3Converter()
        arithmetic = Eq(self.atom, BoolVal("False"))
        flag = Eq(Bool("flag"), BoolVal("True"))
        unregistered = Gt(self.x, RealVal("2"))
        cubes = [Not(And(children)) for children in ([], [arithmetic],
                                                     [flag, arithmetic, unregistered])]
        expected = [z3Obj(cube) for cube in cubes]
        with converter.conversion_scope([self.atom]):
            converter.convert(arithmetic)
            converter.convert(flag)
            with patch("stlmc.solver.z3.converter.z3Obj", wraps=z3Obj) as translate:
                for _ in range(2):
                    for cube, native in zip(cubes, expected):
                        self.assertTrue(converter.convert(cube).eq(native))

            converted = [call.args[0] for call in translate.call_args_list]
            for cached in (self.atom, arithmetic, flag):
                self.assertFalse(any(formula is cached for formula in converted))
            self.assertEqual(sum(formula is unregistered for formula in converted), 2)

    def test_each_model_and_tracking_guard_remains_independent(self):
        solver = Z3IncrementalSolver()
        guards = []
        with solver.conversion_scope([self.atom]):
            native_atom = solver._converter.convert(self.atom)
            self.assertIs(native_atom, solver._converter.convert(self.atom))
            for value, expected, opposite in (("-1", "False", "True"), ("1", "True", "False")):
                with self.subTest(value=value):
                    solver.push()
                    solver.add(Eq(self.x, RealVal(value)))
                    self.assertIs(solver.check(), SolverStatus.SAT)
                    model, _, _ = solver.scenario_model()
                    self.assertEqual(model.eval(self.atom), BoolVal(expected))

                    solver.push()
                    solver.track(Eq(self.atom, BoolVal(opposite)), "polarity")
                    guards.append(solver._track_guards["polarity"])
                    self.assertIs(solver.check(), SolverStatus.UNSAT)
                    self.assertEqual(solver.unsat_core(), {"polarity"})
                    solver.pop()

                    self.assertIs(solver.check(), SolverStatus.SAT)
                    self.assertEqual(solver.model().eval(self.atom), BoolVal(expected))
                    solver.pop()

        self.assertFalse(guards[0].eq(guards[1]))
        self.assertIsNot(native_atom, solver._converter.convert(self.atom))


if __name__ == "__main__":
    unittest.main()
