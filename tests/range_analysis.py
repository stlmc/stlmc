"""Conservative simplification of implicit flow range conditions."""

import unittest
import warnings

from stlmc.constraints.constraints import BoolVal, Forall, Geq, Gt, Leq, Lt, Real, RealVal
from stlmc.constraints.range_analysis import analyze_range_conditions
from stlmc.constraints.range_conditions import make_range_conditions
from stlmc.parser.flow_warnings import ClosedFormFlowWarning
from stlmc.parser.model_visitor import ModelVisitor


def conditions_for(flow, invariant="true", domain="(0, 3]", declarations=""):
    source = f"""bool active;
const limit = 3;
{domain} x;
{declarations}
{{ mode: active; inv: {invariant}; flow: {flow} jump: }}
init: active; x = 1;
proposition:
goal: reach x = 2;
"""
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", ClosedFormFlowWarning)
        model, _, _, _ = ModelVisitor().parse_text(source, source_name="range.model")
    module = model.modules[0]
    variable = Real("x")
    return analyze_range_conditions(
        variable, model.range_dict[variable], module["flow"], module["inv"],
        model.const_dict,
    )


class RangeAnalysisTest(unittest.TestCase):
    def test_comparison_shape_order_and_tagging(self):
        variable = Real("x")
        domain = True, 0.0, 3.0, False
        lower, upper = make_range_conditions(variable, domain, is_range=True)
        self.assertEqual((lower, upper), (
            Geq(variable, RealVal(0.0)), Lt(variable, RealVal(3.0)),
        ))
        self.assertTrue(lower.is_range and upper.is_range)
        self.assertEqual(
            make_range_conditions(variable, (False, float("-inf"), float("inf"), False)),
            (),
        )
        only_upper, = make_range_conditions(variable, (False, float("-inf"), 3.0, True))
        self.assertIsInstance(only_upper, Leq)
        self.assertFalse(only_upper.is_range)

    def test_parsed_affine_solution_with_correct_initial_value(self):
        self.assertEqual(conditions_for("x(t) = x(0) + limit * t;"), ())
        self.assertEqual(conditions_for("x(t) = x(0) + x(0) * t;"), ())

    def test_shared_monotonicity_requires_initial_identity(self):
        lower, = conditions_for("x(t) = x(0) + t * (1 - t);")
        self.assertIsInstance(lower, Gt)
        self.assertFalse(lower.is_range)
        for flow in ("x(t) = 2 * x(0) + t;", "x(t) = 2 * x(0) + t * t;"):
            with self.subTest(flow=flow):
                lower, upper = conditions_for(flow)
                self.assertIsInstance(lower, Gt)
                self.assertIsInstance(upper, Leq)
                self.assertFalse(lower.is_range or upper.is_range)

    def test_same_sign_time_polynomial_proves_monotonicity(self):
        for flow in (
            "x(t) = x(0) + 2*t*t + t*t*t;",
            "x(t) = x(0) - limit*t - t*t;",
            "x(t) = x(0) + t*t + t*t*t - t*t*t;",
        ):
            with self.subTest(flow=flow):
                self.assertEqual(conditions_for(flow), ())
        for flow in (
            "x(t) = x(0) + t * (1 - t);",
            "x(t) = x(0) + x(0)*t + t*t;",
        ):
            with self.subTest(flow=flow):
                lower, = conditions_for(flow)
                self.assertIsInstance(lower, Gt)

    def test_closed_form_can_reuse_only_an_unconditional_scalar_comparison(self):
        flow = "x(t) = x(0) + t * (1 - t);"
        for invariant in ("x >= 0", "x > -1", "4 > x", "(and (x >= 0) (x < 4))"):
            with self.subTest(invariant=invariant):
                self.assertEqual(conditions_for(flow, invariant), ())
        for invariant in ("(or (x > -1) (x < 4))", "x + x >= -1", "0 <= x + x", "x >= v"):
            with self.subTest(invariant=invariant):
                lower, = conditions_for(
                    flow + " v(t) = v(0) + t;", invariant, declarations="[0, 3] v;",
                )
                self.assertIsInstance(lower, Gt)
        self.assertEqual(len(conditions_for("x(t) = 2*x(0) + t*t;", "x >= 0")), 2)
        self.assertEqual(len(conditions_for("d/dt[x] = x;", "x >= 0")), 2)
        self.assertEqual(len(conditions_for("d/dt[x] = x;", "x >= -1")), 2)

    def test_polynomial_optimization_matches_two_explicit_bounds(self):
        cases = (
            ("x(t) = x(0) + t;", "", "true"),
            ("x(t) = x(0) - t;", "", "true"),
            ("x(t) = x(0) + x(0)*t;", "", "true"),
            ("x(t) = x(0) + 2*t - t*t;", "", "true"),
            ("x(t) = x(0) + t*t - 2*t;", "", "true"),
            ("x(t) = x(0) + t*t*t - 3*t*t + 2*t;", "", "true"),
            ("x(t) = x(0) + t*t + t*t*t;", "", "true"),
            ("x(t) = x(0) - 2*t - t*t;", "", "true"),
            ("x(t) = x(0) + 2*t - t*t;", "", "x > -1"),
            ("x(t) = x(0) + 2*t - t*t;", "", "(or (x > -1) (x < 2))"),
            ("d/dt[x] = v; d/dt[v] = 0;", "[-2, 2] v;", "true"),
            ("d/dt[x] = v; d/dt[v] = -1;", "[-2, 2] v;", "true"),
        )
        for flow, declarations, invariant in cases:
            for domain in ("[0, 1]", "(0, 1]", "[0, 1)", "(0, 1)"):
                with self.subTest(flow=flow, domain=domain, invariant=invariant):
                    self.assert_matches_explicit_bounds(flow, declarations, invariant, domain)

    def assert_matches_explicit_bounds(self, flow, declarations, invariant, domain):
        import z3
        from stlmc.constraints.substitution import substitution
        from stlmc.solver.z3 import z3Obj

        def segment(mode_invariant):
            source = f"""{domain} x;
{declarations}
{{ mode: true; inv: {mode_invariant}; flow: {flow} jump: }}
init: x = 0.5;
goal: reach x = 1;
"""
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", ClosedFormFlowWarning)
                model = ModelVisitor().parse_text(source)[0]
            # Leave initial values and segment duration symbolic.
            step, _ = model.k_step_consts(0, is_final=True)
            return z3Obj(substitution(step, model.boolean_abstract))

        lower = ">=" if domain[0] == "[" else ">"
        upper = "<=" if domain[-1] == "]" else "<"
        full = f"(and {invariant} (x {lower} 0) (x {upper} 1))"
        solver = z3.SolverFor("QF_NRA")
        solver.add(z3.Real("tau_0") == 0, z3.Real("tau_1") > 0)
        solver.add(z3.Xor(segment(invariant), segment(full)))
        self.assertEqual(solver.check(), z3.unsat)

    def test_ode_bounds_and_observer_share_the_analysis(self):
        model, *_ = ModelVisitor().parse_text("""
[0, 5] x;
[0, 5] v;
{ mode: true; inv: true; flow: d/dt[x] = v; d/dt[v] = -1; jump: }
init: x = 0; v = 1;
goal: reach x = 1;
""")
        observer = model.with_reach_observer(BoolVal("True"))
        self.assertIs(observer.range_encoding, model.range_encoding)
        bounds = model.range_encoding.invariant_conditions(0)
        self.assertEqual([type(c) for c in bounds], [Geq, Leq])
        self.assertTrue(all(c.left == Real("x") and not c.is_range for c in bounds))
        self.assertTrue(all(c.is_range for c in model.make_range_consts(1)[0].children))
        observer.k_step_consts(0, is_final=True)
        self.assertFalse(observer.boolean_abstract)
        model.k_step_consts(1)
        quantified = [c for c in model.boolean_abstract.values() if isinstance(c, Forall)]
        self.assertEqual(len(quantified), 2)
        self.assertEqual([c.const.left.id for c in quantified], ["x_1_0", "x_1_0"])

    def test_parsed_constant_and_state_dependent_ode_rate(self):
        self.assertEqual(conditions_for("d/dt[x] = limit / 2;"), ())
        self.assertEqual(len(conditions_for("d/dt[x] = x;")), 2)

    def test_frozen_and_changing_rate_dependencies(self):
        self.assertEqual(conditions_for(
            "d/dt[x] = v; d/dt[v] = 0;", declarations="[-2, 2] v;",
        ), ())
        self.assertEqual(conditions_for(
            "d/dt[x] = v + limit; d/dt[v] = x - x;", declarations="[-2, 2] v;",
        ), ())
        self.assertEqual(len(conditions_for(
            "d/dt[x] = v; d/dt[v] = -1;", declarations="[-2, 2] v;",
        )), 2)

    def test_only_conjunctive_bounds_are_used_for_implication(self):
        flow = "d/dt[x] = x;"
        self.assertEqual(conditions_for(flow, "(and (0 < x) (x <= limit))"), ())
        lower, = conditions_for(flow, "(and (x >= 0) (limit >= x))")
        self.assertIsInstance(lower, Gt)
        upper, = conditions_for(flow, "x >= 1")
        self.assertIsInstance(upper, Leq)
        self.assertEqual(len(conditions_for("d/dt[x] = x;", "(or (0 < x) (x <= limit))")), 2)

    def test_compound_invariant_does_not_bound_an_individual_ode_variable(self):
        for invariant in ("v + 2*x >= 0", "0 <= v + 2*x"):
            with self.subTest(invariant=invariant):
                lower, upper = conditions_for(
                    "d/dt[x] = x; d/dt[v] = v;", invariant, "[-100, 100]", "[-100, 100] v;",
                )
                self.assertIsInstance(lower, Geq)
                self.assertIsInstance(upper, Leq)

    def test_strictness_and_exact_range(self):
        flow = "d/dt[x] = x;"
        upper, = conditions_for(flow, "(and (x >= 0) (x <= 3))", "[0, 3)")
        self.assertIsInstance(upper, Lt)
        self.assertEqual(conditions_for(flow, "x = 0", "[0]"), ())


if __name__ == "__main__":
    unittest.main()
