"""Declared ranges constrain the interior of continuous trajectories."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


PARABOLA = """{range} x;
[0, 3] c;
{{
    mode: true;
    inv: true;
    flow: x(t) = x(0) + 2*t - 2*c(0)*t - t*t;
          c(t) = c(0) + t;
    jump:
}}
init: x = 0; c = 0;
goal: {goal};
"""

DEADLINE_RESET = """bool active;
[0, 1] x;
[0, 3] c;
{{
    mode: active;
    inv: true;
    flow: x(t) = x(0) + 2*t - 2*c(0)*t - t*t;
          c(t) = c(0) + t;
    jump: c = 2 => (and (not active') (x' = {reset}) (c' = c));
}}
{{
    mode: (not active);
    inv: true;
    flow: x(t) = x(0);
          c(t) = c(0);
    jump:
}}
init: active; x = 0; c = 0;
goal: reach (not active);
"""

TWO_MODE_PARABOLA = """\
bool active;
[0, 1] x;
[0, 3] c;
{
    mode: active;
    inv: true;
    flow: x(t) = x(0) + 2*t - 2*c(0)*t - t*t;
          c(t) = c(0) + t;
    jump:
}
{
    mode: (not active);
    inv: true;
    flow: x(t) = x(0) + 2*t - 2*c(0)*t - t*t;
          c(t) = c(0) + t;
    jump:
}
init: active; x = 0; c = 0;
goal: false;
"""

STRATEGIES = (
    (False, "symbolic"),
    (False, "explicit"),
    (True, "symbolic"),
    (True, "explicit"),
)


class RangeInvariantTest(unittest.TestCase):
    def assert_status(self, model, expected, *, two_step, path, bound, time_bound,
                      concrete=False, smt_preprocess=False):
        with TemporaryDirectory(prefix="stlmc-range-invariant-") as directory:
            work = Path(directory)
            model_path = work / "range.model"
            config_path = work / "range.cfg"
            model_path.write_text(model, encoding="utf-8")
            config_path.write_text(
                f"""common {{
    bound = {bound}
    time-bound = {time_bound}
    solver = "z3"
    threshold = 0
    two-step = "{str(two_step).lower()}"
    path-strategy = "{path}"
    concrete = "{str(concrete).lower()}"
    smt-preprocess = "{str(smt_preprocess).lower()}"
    parallel = "false"
    visualize = "false"
    verbose = "false"
}}
""",
                encoding="utf-8",
            )
            result = subprocess.run(
                [sys.executable, "-c",
                 "from stlmc.cli.mc import main; raise SystemExit(main())",
                 str(model_path), "-model-cfg", str(config_path)],
                cwd=work, capture_output=True, text=True, timeout=30,
            )
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertIn("status      : " + expected, output)

    def test_interior_escape_and_open_boundary_contact(self):
        # Endpoints at c=0 and c=2 both give x=0. At c=1 the flow touches x=1.
        # The split at the peak and the observation each count toward the bound.
        cases = (
            ("[0, 0.75]", "unreachable up to bound 2"),
            ("[0, 1)", "unreachable up to bound 2"),
            ("[0, 1]", "reachable at bound 2"),
        )
        for two_step, path in STRATEGIES:
            for bounds, expected in cases:
                with self.subTest(two_step=two_step, path=path, bounds=bounds):
                    self.assert_status(
                        PARABOLA.format(range=bounds, goal="reach (c = 2)"),
                        expected, two_step=two_step, path=path, bound=2, time_bound=3,
                    )

    def test_lower_bound_and_pre_reset_endpoint(self):
        valley = PARABOLA.replace("+ 2*t - 2*c(0)*t - t*t", "- 2*t + 2*c(0)*t + t*t")
        self.assert_status(
            valley.format(range="[-0.75, 0]", goal="reach (c = 2)"),
            "unreachable up to bound 2", two_step=False, path="symbolic",
            bound=2, time_bound=3,
        )
        # At the deadline x reaches 1 and resets to 0. An open domain excludes
        # that pre-reset value even though the source invariant allows the jump.
        for domain, expected in (("[0, 1]", "reachable at bound 0"),
                                 ("[0, 1)", "unreachable up to bound 0")):
            source = DEADLINE_RESET.replace("[0, 1]", domain).replace(
                "c = 2 =>", "c = 1 =>"
            ).replace("inv: true;", "inv: x < 1;", 1)
            with self.subTest(domain=domain):
                self.assert_status(
                    source.format(reset=0), expected, two_step=True, path="symbolic",
                    bound=0, time_bound=1,
                )

    def test_deadline_jump_checks_the_post_reset_range(self):
        for two_step, path in STRATEGIES:
            for reset, expected in (
                ("0.5", "reachable at bound 1"),
                ("2", "unreachable up to bound 1"),
            ):
                with self.subTest(two_step=two_step, path=path, reset=reset):
                    self.assert_status(
                        DEADLINE_RESET.format(reset=reset), expected,
                        two_step=two_step, path=path, bound=1, time_bound=2,
                    )

    def test_concrete_stl_refines_the_selected_modes_range(self):
        for smt_preprocess in (False, True):
            with self.subTest(smt_preprocess=smt_preprocess):
                self.assert_status(
                    TWO_MODE_PARABOLA, "violated at bound 0",
                    two_step=True, path="symbolic", bound=0, time_bound=0.5,
                    concrete=True, smt_preprocess=smt_preprocess,
                )

    def test_stl_also_checks_interior_ranges(self):
        for two_step, path in ((False, "symbolic"), (True, "explicit")):
            for bounds, expected in (
                ("[0, 0.75]", "satisfied up to bound 1"),
                ("[0, 1]", "violated at bound 1"),
            ):
                with self.subTest(two_step=two_step, path=path, bounds=bounds):
                    self.assert_status(
                        PARABOLA.format(range=bounds, goal="false"), expected,
                        two_step=two_step, path=path, bound=1, time_bound=2,
                    )


if __name__ == "__main__":
    unittest.main()
