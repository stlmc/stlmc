import sys
import unittest
from pathlib import Path


PROJECT_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROJECT_ROOT / "src"))

from stlmc.constraints.constraints import Bool, Real
from stlmc.solver.abstract_solver import SolverStatus
from stlmc.solver.dreal import DrealAssignment, DrealInterval, dRealSolver


class DrealAssignmentTest(unittest.TestCase):
    def test_preserves_interval_box_and_midpoint(self):
        assignment = DrealAssignment([
            "x : Real = [1.25, 1.75]",
            "enabled : Bool = true",
        ]).get_assignments()

        value = assignment[Real("x")]
        self.assertIsInstance(value, DrealInterval)
        self.assertEqual(value.lower, "1.25")
        self.assertEqual(value.upper, "1.75")
        self.assertEqual(float(value.midpoint), 1.5)
        self.assertEqual(assignment[Bool("enabled")].value, "True")

    def test_wat_style_native_solution_preserves_reported_delta(self):
        stdout = (b"Solution:\n"
                  b"tau_1 : [0, 8] = [3.999992678464889, 4]\n"
                  b"delta-sat with delta = 0.00100000000000000\n")
        result = dRealSolver._parse_solver_output(0, stdout, b"")
        self.assertIs(result.status, SolverStatus.SAT)
        self.assertEqual(result.result, "False")
        self.assertEqual(result.assignment.sat_kind, "delta-sat")
        self.assertEqual(result.assignment.delta, "0.001")
        self.assertEqual(result.assignment.get_assignments()[Real("tau_1")].upper, "4")

    def test_native_markers_do_not_assume_exact_sat_or_invent_precision(self):
        for stdout, expected in (
            (b"Solution:\ndelta-sat\n", SolverStatus.SAT),
            (b"Solution:\n", SolverStatus.SAT),
            (b"Solution:\nsat\n", SolverStatus.SAT),
            (b"unsat\n", SolverStatus.UNSAT),
            (b"warning: unsatisfied condition\n", SolverStatus.UNKNOWN),
            (b"delta-sat\n", SolverStatus.UNKNOWN),
        ):
            with self.subTest(stdout=stdout):
                result = dRealSolver._parse_solver_output(0, stdout, b"")
                self.assertIs(result.status, expected)
                if expected is SolverStatus.SAT:
                    self.assertEqual(result.assignment.sat_kind, "delta-sat")
                self.assertIsNone(result.assignment.delta)

    def test_tau_interval_is_not_reconstructed_from_dead_duration_state(self):
        assignment = DrealAssignment([
            "tau_1 : Real = [2.0, 2.2]",
        ]).get_assignments()

        self.assertEqual(assignment[Real("tau_1")].lower, "2.0")
        self.assertEqual(assignment[Real("tau_1")].upper, "2.2")

    def test_midpoint_remains_inside_a_narrow_interval(self):
        assignment = DrealAssignment([
            "x : Real = [3.486834135780377, 3.48683414884334]",
        ]).get_assignments()

        value = assignment[Real("x")]
        self.assertLessEqual(float(value.lower), float(value.midpoint))
        self.assertLessEqual(float(value.midpoint), float(value.upper))


if __name__ == "__main__":
    unittest.main()
