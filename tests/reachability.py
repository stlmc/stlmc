import os
import subprocess
import tempfile
import unittest
from pathlib import Path


PROJECT_ROOT = Path(__file__).resolve().parent.parent
DREAL = Path(
    os.environ.get(
        "STLMC_DREAL",
        PROJECT_ROOT / "3rd_party" / "dReal3" / "dReal",
    )
)
STLMC = os.environ.get("STLMC", "stlmc")


MODEL = """\
bool active;
[0, 10] x;
{{
    mode: active = true;
    inv: (and (x >= 0) (x <= 10));
    flow: d/dt[x] = 1;
    jump: x >= 10 => (and (not active') (x' = 0));
}}
{{
    mode: active = false;
    inv: (and (x >= 0) (x <= 10));
    flow: d/dt[x] = 0;
    jump:
}}
init: (and active (x = 0));
proposition:
goal:
    {goal};
"""


OR_JUMP_MODEL = """\
bool active;
[0, 10] x;
{{
    mode: active = true;
    inv: (and (x >= 0) (x <= 10));
    flow: d/dt[x] = 1;
    jump:
        x >= 4 => (and (not active') (x' = 1));
        x >= 5 => (and (not active') (x' = 9));
}}
{{
    mode: active = false;
    inv: (and (x >= 0) (x <= 10));
    flow: d/dt[x] = 0;
    jump:
}}
init: (and active (x = 0));
proposition:
goal:
    {goal};
"""


BOUNDARY_RESET_MODEL = """\
bool active;
[0, 10] x;
{{
    mode: active = true;
    inv: x < 1;
    flow: d/dt[x] = 1;
    jump: x = 1 => (and (not active') (x' = 2));
}}
{{
    mode: active = false;
    inv: x >= 2;
    flow: d/dt[x] = 0;
    jump:
}}
init: (and active (x = 0));
goal: {goal};
"""


TWO_JUMP_DEADLINE_MODEL = """\
int phase;
[0, 10] x;
{{
    mode: phase = 0;
    inv: x < 1;
    flow: d/dt[x] = 1;
    jump: x = 1 => (and (phase' = 1) (x' = 0));
}}
{{
    mode: phase = 1;
    inv: x < 1;
    flow: d/dt[x] = 1;
    jump: x = 1 => (and (phase' = 2) (x' = 2));
}}
{{
    mode: phase = 2;
    inv: x <= 2;
    flow: d/dt[x] = 1;
    jump:
}}
init: (and (phase = 0) (x = 0));
goal: {goal};
"""


class ReachabilityIntegrationTest(unittest.TestCase):
    def test_application_result_interprets_query_semantics(self):
        from stlmc.application.result import interpret_algorithm_result

        self.assertEqual(
            interpret_algorithm_result("True", False).status, "satisfied"
        )
        self.assertFalse(
            interpret_algorithm_result("True", False).has_witness
        )
        self.assertEqual(
            interpret_algorithm_result("True", True).status, "reachable"
        )
        self.assertTrue(
            interpret_algorithm_result("True", True).has_witness
        )

    def run_model(self, goal, *, threshold="0.01", two_step=False,
                  extra_args=(), visualize=False, solver="dreal", bound=0,
                  solver_batch_size=1, path_strategy="symbolic",
                  model_template=MODEL, time_bound=12):
        with tempfile.TemporaryDirectory(prefix="stlmc-reach-") as directory:
            work = Path(directory)
            model = work / "reach.model"
            config = work / "reach.cfg"
            model.write_text(
                model_template.format(goal=goal), encoding="utf-8"
            )
            config.write_text(
                """\
common {{
    bound = {bound}
    time-bound = {time_bound}
    threshold = {threshold}
    solver = "{solver}"
    path-strategy = "{path_strategy}"
    two-step = "{two_step}"
    parallel = "false"
    solver-batch-size = {solver_batch_size}
    visualize = "{visualize}"
    verbose = "false"
}}
dreal {{
    precision = 0.001
    ode-order = 20
    executable-path = "{dreal}"
}}
""".format(
                    threshold=threshold,
                    bound=bound,
                    time_bound=time_bound,
                    two_step=str(two_step).lower(),
                    visualize=str(visualize).lower(),
                    solver=solver,
                    path_strategy=path_strategy,
                    solver_batch_size=solver_batch_size,
                    dreal=DREAL,
                ),
                encoding="utf-8",
            )
            completed = subprocess.run(
                [STLMC, str(model), "-model-cfg", str(config), *extra_args],
                cwd=work,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=30,
            )
            artifacts = sorted(path.name for path in work.glob("reach_b*_*"))
            return completed, artifacts

    def test_dreal_checks_native_ode_range_between_endpoints(self):
        # x = 2t - t² reaches 1 at t = 1, then returns to 0. As in the
        # interior-peak smoke case, pin the native solver's integration step.
        model = """[0, 0.75] x;
[0, 3] c;
{{ mode: true; inv: true;
   flow: d/dt[x] = 2 - 2*c; d/dt[c] = 1;
   jump:
}}
init: x = 0; c = 0;
goal: {goal};
"""
        for two_step in (False, True):
            with self.subTest(two_step=two_step):
                result, _ = self.run_model(
                    "reach c = 2", threshold="0", bound=2, time_bound=3,
                    two_step=two_step, model_template=model,
                    extra_args=("-ode-step", "0.01"),
                )
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn("unreachable up to bound 2", result.stdout)

    def test_dreal_reports_candidate_at_flow_observation_bound(self):
        completed, _ = self.run_model(
            "reach (and (x >= 4) (x <= 6))", bound=1
        )
        self.assertEqual(completed.returncode, 0, completed.stdout)
        self.assertIn("query       : reachability goal", completed.stdout)
        self.assertIn("status      : reachability candidate at bound 1", completed.stdout)

        self.assertIn("query=delta-sat", completed.stdout)
        self.assertIn("guarantee   : SMT query is delta-satisfiable (delta = 0.001)", completed.stdout)

    def test_dreal_initial_reach_compares_equal_numeric_literals(self):
        model = """[0, 30] x;
{{ mode: true;
   inv: x = INVARIANT_VALUE;
   flow: d/dt[x] = 0;
   jump:
}}
init: x = 20;
goal: {goal};
"""
        for invariant, status in (
            ("20", "reachability candidate at bound 0"),
            ("20.0", "reachability candidate at bound 0"),
            ("20.5", "unreachable up to bound 0"),
        ):
            with self.subTest(invariant=invariant):
                completed, _ = self.run_model(
                    "reach x > 19", threshold="0", two_step=False, bound=0, time_bound=20,
                    model_template=model.replace("INVARIANT_VALUE", invariant),
                )
                self.assertEqual(completed.returncode, 0, completed.stdout)
                self.assertIn(f"status      : {status}", completed.stdout)

    def test_unknown_goal_label_reports_available_labels(self):
        completed, _ = self.run_model(
            "[known]: (x >= 0)",
            extra_args=("-goal", "missing"),
        )
        self.assertEqual(completed.returncode, 2, completed.stdout)
        self.assertIn("unknown goal label(s): missing", completed.stdout)
        self.assertIn("available goals: known", completed.stdout)

    def test_unreachable_up_to_zero_jump_bound(self):
        completed, _ = self.run_model("reach (x >= 11)")
        self.assertEqual(completed.returncode, 0, completed.stdout)
        self.assertIn("status      : unreachable up to bound 0", completed.stdout)

    def test_search_stops_at_first_candidate_bound(self):
        completed, _ = self.run_model(
            "reach (not active)", bound=2
        )
        self.assertEqual(completed.returncode, 0, completed.stdout)
        self.assertIn("bound=0", completed.stdout)
        self.assertIn("bound=1", completed.stdout)
        self.assertNotIn("bound=2", completed.stdout)
        self.assertIn("status      : reachability candidate at bound 1", completed.stdout)

    def test_threshold_relaxes_reach_target(self):
        completed, _ = self.run_model(
            "reach (x >= 10.5)", threshold="0.6", bound=1
        )
        self.assertEqual(completed.returncode, 0, completed.stdout)
        self.assertIn("status      : reachability candidate at bound 1", completed.stdout)

    def test_observer_distinguishes_initial_flow_and_reset_states(self):
        cases = (
            ("reach (x = 0)", 0, 2, "reachable at bound 0"),
            ("reach (x = 0.5)", 0, 2, "unreachable up to bound 0"),
            ("reach (x = 0.5)", 1, 2, "reachable at bound 1"),
            ("reach (not active)", 0, 2, "unreachable up to bound 0"),
            ("reach (and (not active) (x = 2))", 1, 2, "reachable at bound 1"),
            ("reach (and active (x = 1))", 1, 2, "unreachable up to bound 1"),
            ("reach (not active)", 0, 1, "reachable at bound 0"),
        )
        for two_step in (False, True):
            for path_strategy in ("symbolic", "explicit"):
                for goal, bound, time_bound, status in cases:
                    with self.subTest(two_step=two_step, path_strategy=path_strategy,
                                      goal=goal, bound=bound, time_bound=time_bound):
                        completed, _ = self.run_model(
                            goal, threshold="0", two_step=two_step, solver="z3",
                            bound=bound, path_strategy=path_strategy,
                            model_template=BOUNDARY_RESET_MODEL, time_bound=time_bound,
                        )
                        self.assertEqual(completed.returncode, 0, completed.stdout)
                        self.assertIn(f"status      : {status}", completed.stdout)

    def test_observer_relaxes_target_only_once(self):
        completed, _ = self.run_model(
            "reach (x >= 10.7)", threshold="0.6", solver="z3", bound=1
        )
        self.assertEqual(completed.returncode, 0, completed.stdout)
        self.assertIn("status      : unreachable up to bound 1", completed.stdout)

    def test_reach_at_deadline_requires_a_valid_declared_jump(self):
        destination = "inv: x >= 2;\n    flow: d/dt[x] = 0;"
        terminal_reset = BOUNDARY_RESET_MODEL.replace(
            destination, "inv: x <= 2;\n    flow: d/dt[x] = 1;"
        )
        reset_goal = "reach (and (not active) (x = 2))"
        self_loop = terminal_reset.replace(
            "jump: x = 1 => (and (not active') (x' = 2));",
            "jump: x = 1 => (and active' (x' = x));",
        ).replace("inv: x < 1;", "inv: x <= 1;")
        self_loop_goal = "reach (and active (x = 1))"
        cases = (
            ("declared reset", terminal_reset, reset_goal, 0, "reachable at bound 0"),
            ("disabled guard", terminal_reset.replace("jump: x = 1", "jump: x = 1.5"),
             reset_goal, 1, "unreachable up to bound 1"),
            ("invalid destination", terminal_reset.replace("inv: x <= 2;", "inv: x > 2;"),
             reset_goal, 1, "unreachable up to bound 1"),
            ("wrong reset value", terminal_reset.replace("(x' = 2)", "(x' = 1)"),
             reset_goal, 1, "unreachable up to bound 1"),
            ("declared self-loop", self_loop, self_loop_goal, 0, "reachable at bound 0"),
            ("identity split", self_loop.replace("jump: x = 1 => (and active' (x' = x));", "jump:"),
             self_loop_goal, 1, "unreachable up to bound 1"),
        )
        for two_step in (False, True):
            for path_strategy in ("symbolic", "explicit"):
                for case, model_template, goal, bound, status in cases:
                    with self.subTest(case=case, two_step=two_step, path_strategy=path_strategy):
                        completed, _ = self.run_model(
                            goal, threshold="0", two_step=two_step, solver="z3",
                            bound=bound, path_strategy=path_strategy,
                            model_template=model_template, time_bound=1,
                        )
                        self.assertEqual(completed.returncode, 0, completed.stdout)
                        self.assertIn(f"status      : {status}", completed.stdout)

    def test_only_the_jump_at_the_deadline_is_exempt_from_the_bound(self):
        for two_step in (False, True):
            for path_strategy in ("symbolic", "explicit"):
                for bound, status in (
                    (0, "unreachable up to bound 0"),
                    (1, "reachable at bound 1"),
                ):
                    with self.subTest(two_step=two_step, path_strategy=path_strategy, bound=bound):
                        completed, _ = self.run_model(
                            "reach (and (phase = 2) (x = 2))",
                            threshold="0", solver="z3", two_step=two_step,
                            path_strategy=path_strategy, bound=bound,
                            model_template=TWO_JUMP_DEADLINE_MODEL, time_bound=2,
                        )
                        self.assertEqual(completed.returncode, 0, completed.stdout)
                        self.assertIn(f"status      : {status}", completed.stdout)

    def test_reach_can_stop_without_positive_flow_from_the_accepted_state(self):
        destination = "inv: x >= 2;\n    flow: d/dt[x] = 0;"
        terminal_reset = BOUNDARY_RESET_MODEL.replace(
            destination, "inv: x <= 2;\n    flow: d/dt[x] = 1;"
        )
        cases = (
            ("initial", BOUNDARY_RESET_MODEL.replace("inv: x < 1;", "inv: x <= 0;"),
             "reach (x = 0)", 0, "reachable at bound 0"),
            ("valid reset", terminal_reset, "reach (not active)", 1, "reachable at bound 1"),
            ("invalid reset", BOUNDARY_RESET_MODEL.replace(
                destination, "inv: x > 2;\n    flow: d/dt[x] = 1;"
            ), "reach (not active)", 1, "unreachable up to bound 1"),
            ("STL horizon", terminal_reset.replace("d/dt[x] = 1", "x(t) = x(0) + t"),
             "[][0,2) (x < 2)", 1, "satisfied up to bound 1"),
        )
        for two_step in (False, True):
            for path_strategy in ("symbolic", "explicit"):
                for case, model_template, goal, bound, status in cases:
                    with self.subTest(case=case, two_step=two_step, path_strategy=path_strategy):
                        completed, _ = self.run_model(
                            goal, threshold="0", two_step=two_step, solver="z3",
                            bound=bound, path_strategy=path_strategy,
                            model_template=model_template, time_bound=2,
                        )
                        self.assertEqual(completed.returncode, 0, completed.stdout)
                        self.assertIn(f"status      : {status}", completed.stdout)

    def test_initial_target_respects_constant_and_boolean_invariants(self):
        for two_step in (False, True):
            for invariant, status in (
                ("true", "reachable at bound 0"),
                ("false", "unreachable up to bound 0"),
                ("active", "reachable at bound 0"),
                ("(not active)", "unreachable up to bound 0"),
                ("(and (not active) (x >= 0))", "unreachable up to bound 0"),
            ):
                with self.subTest(two_step=two_step, invariant=invariant):
                    model_template = BOUNDARY_RESET_MODEL.replace(
                        "inv: x < 1;", f"inv: {invariant};"
                    )
                    completed, _ = self.run_model(
                        "reach (x = 0)", threshold="0", solver="z3",
                        two_step=two_step, model_template=model_template,
                    )
                    self.assertEqual(completed.returncode, 0, completed.stdout)
                    self.assertIn(f"status      : {status}", completed.stdout)

    def test_dreal_concrete_reach_accepts_a_terminal_state(self):
        initial = BOUNDARY_RESET_MODEL.replace("inv: x < 1;", "inv: x <= 0;")
        reset = BOUNDARY_RESET_MODEL.replace("inv: x < 1;", "inv: x <= 1;").replace(
            "inv: x >= 2;\n    flow: d/dt[x] = 0;",
            "inv: x <= 2;\n    flow: d/dt[x] = 1;",
        )
        for bound, goal, model_template in (
            (0, "reach (x = 0)", initial),
            (1, "reach (not active)", reset),
        ):
            with self.subTest(bound=bound):
                completed, _ = self.run_model(
                    goal, bound=bound, threshold="0", two_step=True,
                    extra_args=("-concrete",), model_template=model_template,
                )
                self.assertEqual(completed.returncode, 0, completed.stdout)
                self.assertIn(f"status      : reachability candidate at bound {bound}", completed.stdout)

    def test_two_step_uses_same_reach_semantics(self):
        completed, _ = self.run_model(
            "reach (and (x >= 4) (x <= 6))", bound=1, two_step=True
        )
        self.assertEqual(completed.returncode, 0, completed.stdout)
        self.assertIn("algorithm   : two-step reachability", completed.stdout)
        self.assertIn("status      : reachability candidate at bound 1", completed.stdout)
        self.assertIn("candidate=scenario", completed.stdout)
        self.assertNotIn("counterexample=scenario", completed.stdout)

    def test_two_step_flushes_partial_solver_batch(self):
        completed, _ = self.run_model(
            "reach (and (x >= 4) (x <= 6))",
            bound=1,
            two_step=True,
            solver_batch_size=8,
        )
        self.assertEqual(completed.returncode, 0, completed.stdout)
        self.assertIn("status      : reachability candidate at bound 1", completed.stdout)

    def test_two_step_preserves_disjunctive_jump_resets(self):
        goals = (
            "reach (and (not active) (x <= 2))",
            "reach (and (not active) (x >= 8))",
        )
        for two_step in (False, True):
            for goal in goals:
                with self.subTest(two_step=two_step, goal=goal):
                    completed, _ = self.run_model(
                        goal, bound=1, two_step=two_step,
                        model_template=OR_JUMP_MODEL,
                    )
                    self.assertEqual(completed.returncode, 0, completed.stdout)
                    self.assertIn(
                        "status      : reachability candidate at bound 1", completed.stdout
                    )

            with self.subTest(two_step=two_step, goal="middle reset"):
                completed, _ = self.run_model(
                    "reach (and (not active) (and (x >= 4) (x <= 6)))",
                    bound=1, two_step=two_step,
                    model_template=OR_JUMP_MODEL,
                )
                self.assertEqual(completed.returncode, 0, completed.stdout)
                self.assertIn(
                    "status      : unreachable up to bound 1",
                    completed.stdout,
                )

    def test_explicit_paths_support_one_step_and_two_step(self):
        for two_step in (False, True):
            with self.subTest(two_step=two_step):
                completed, _ = self.run_model(
                    "reach (not active)",
                    bound=1,
                    two_step=two_step,
                    path_strategy="explicit",
                )
                self.assertEqual(completed.returncode, 0, completed.stdout)
                self.assertIn("status      : reachability candidate at bound 1", completed.stdout)

    def test_explicit_paths_support_stl_one_step_and_two_step(self):
        for two_step in (False, True):
            with self.subTest(two_step=two_step):
                completed, _ = self.run_model(
                    "<>[0, 1] (x >= 0)",
                    two_step=two_step,
                    path_strategy="explicit",
                )
                self.assertEqual(completed.returncode, 0, completed.stdout)
                self.assertIn("status      : satisfied up to bound 0", completed.stdout)

    def test_supported_solvers_report_reachability_with_their_guarantees(self):
        for solver in ("cvc5", "z3", "yices", "dreal"):
            with self.subTest(solver=solver):
                completed, _ = self.run_model(
                    "reach (and (x >= 4) (x <= 6))", solver=solver, bound=1
                )
                self.assertEqual(completed.returncode, 0, completed.stdout)
                status = "reachability candidate" if solver == "dreal" else "reachable"
                self.assertIn(f"status      : {status} at bound 1", completed.stdout)

    def test_reach_option_rejects_temporal_goal(self):
        completed, _ = self.run_model(
            "<>[0, 1] (x >= 4)", extra_args=("-reach",)
        )
        self.assertEqual(completed.returncode, 2, completed.stdout)
        self.assertIn(
            "reachability requires a state formula without temporal operators",
            completed.stdout,
        )

    def test_reach_option_wraps_an_ordinary_state_goal(self):
        completed, _ = self.run_model("x >= 4", bound=1, extra_args=("-reach",))
        self.assertEqual(completed.returncode, 0, completed.stdout)
        self.assertIn("status      : reachability candidate at bound 1", completed.stdout)

    def test_reachable_query_writes_witness_artifact(self):
        completed, artifacts = self.run_model(
            "reach (and (x >= 4) (x <= 6))", bound=1, visualize=True
        )
        self.assertEqual(completed.returncode, 0, completed.stdout)
        self.assertTrue(
            any(name.endswith(".witness") for name in artifacts), artifacts
        )
        self.assertFalse(
            any(name.endswith(".counterexample") for name in artifacts),
            artifacts,
        )


if __name__ == "__main__":
    unittest.main()
