"""dReal must see a single spelling for equal numeric literals."""

from decimal import localcontext
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from stlmc.constraints.constraints import And, Div, Eq, IntVal, Real, RealVal
from stlmc.solver.dreal import DRealConverter, drealObj


class DRealNumeralTest(unittest.TestCase):
    def test_equal_literals_across_conjuncts(self):
        x = Real("x")
        formula = And([Eq(x, RealVal("20.0")), Eq(IntVal("20"), x)])
        self.assertEqual(DRealConverter().convert(formula), "(and (= x 20) (= 20 x))")
        self.assertEqual(formula.children[0].right.value, "20.0")

    def test_equivalent_spellings(self):
        for expected, values in (
            ("0", ["0", "-0.00", "0E+42", 0.0]),
            ("20", ["020.000", "2e1", "200e-1", 20.0]),
            ("-100", ["-1.00E+2", "-100.00"]),
            ("0.1", ["0.100", "1e-1", "10.00e-2"]),
        ):
            for value in values:
                with self.subTest(value=value):
                    self.assertEqual(drealObj(RealVal(value)), expected)

    def test_precision_is_independent_of_decimal_context(self):
        with localcontext() as context:
            context.prec = 4
            for value in ("0.123456789012345678901234567891", "0.123456789012345678901234567892",
                          "9007199254740993"):
                self.assertEqual(drealObj(RealVal(value)), value)
            self.assertEqual(drealObj(Div(RealVal("7.0"), RealVal("160.00"))), "(/ 7 160)")

    def test_large_exponents_stay_compact(self):
        self.assertEqual(drealObj(RealVal("10.0e999999")), "1e+1000000")
        self.assertEqual(drealObj(RealVal("-10e-1000001")), "-1e-1000000")


if __name__ == "__main__":
    unittest.main()
