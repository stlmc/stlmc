"""Exact constant ODE rates across and within modes."""

import unittest

from stlmc.constraints.constraints import Div, Function, Neg, Ode, Pow, Real, RealVal
from stlmc.constraints.rate_analysis import analyze_constant_rates


class ConstantRateAnalysisTest(unittest.TestCase):
    def test_exact_rate_intersection_across_modes(self):
        x, y, z, different, dependent, missing, bad = map(
            Real, ("x", "y", "z", "different", "dependent", "missing", "bad")
        )
        constant = Real("r")
        first = Ode([x, y, z, different, dependent, missing, bad],
                    [constant, Neg(RealVal("2")), RealVal("0"), RealVal("1"),
                     x, RealVal("2"), Div(RealVal("1"), RealVal("0"))])
        second = Ode([z, y, x, different, dependent, bad],
                     [RealVal("0.0"), RealVal("-2.0"), Div(RealVal("1"), RealVal("8")),
                      RealVal("2"), y, RealVal("1")])
        result = analyze_constant_rates(
            [{"flow": first}, {"flow": second}], {constant: RealVal("0.125")},
        )
        self.assertEqual(list(result.common), [x, y, z])
        self.assertEqual(repr(result.common[x]), repr(Div(RealVal("1"), RealVal("8"))))
        self.assertEqual(result.per_mode, {
            0: {different: RealVal("1"), missing: RealVal("2")},
            1: {different: RealVal("2"), bad: RealVal("1")},
        })

    def test_invalid_or_non_ode_modes_do_not_discard_other_modes(self):
        x = Real("x")
        valid = Ode([x], [RealVal("2")])
        for unsupported in (
            Function([x], [RealVal("0")]),
            Ode([x], [Pow(RealVal("0"), RealVal("0"))]),
            Ode([x, x], [RealVal("1"), RealVal("2")]),
            Ode([x], []),
        ):
            with self.subTest(flow=unsupported):
                result = analyze_constant_rates(
                    [{"flow": unsupported}, {"flow": valid}, {}], {},
                )
                self.assertFalse(result.common)
                self.assertEqual(result.per_mode, {1: {x: RealVal("2")}})

    def test_no_modes_and_single_mode(self):
        self.assertFalse(analyze_constant_rates([], {}).common)
        self.assertFalse(analyze_constant_rates([], {}).per_mode)
        x = Real("x")
        result = analyze_constant_rates([{"flow": Ode([x], [RealVal("1")])}], {})
        self.assertEqual(result.common, {x: RealVal("1")})
        self.assertFalse(result.per_mode)


if __name__ == "__main__":
    unittest.main()
