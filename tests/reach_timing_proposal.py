"""Check optional exact Z3 timing proposals without running dReal."""

import unittest

import z3

from stlmc.constraints.constraints import And, Bool, Eq, Gt, Lt, Real, RealVal
from stlmc.solver.common import SolverStatus
from stlmc.solver.dreal import drealObj
from stlmc.solver.z3 import Z3IncrementalSolver, z3Obj


class ReachTimingProposalTest(unittest.TestCase):
    def test_exact_grid_proposal_respects_path_and_keeps_scenario_state(self):
        solver = Z3IncrementalSolver()
        start, jump, end = (Real(f"tau_{index}") for index in range(3))
        choose = Bool("choose")
        solver.add(And([Eq(start, RealVal("0")), choose]))
        solver.push()
        solver.track(Gt(end, RealVal("0.04")), "terminal")
        self.assertEqual(solver.check(), SolverStatus.SAT)
        _, choices, _ = solver.scenario_model()

        proposal = solver.propose_reach_times(1, "0.7", And([
            Eq(start, RealVal("0")), Gt(jump, RealVal("0.02")),
            Gt(end, RealVal("0.04")),
        ]))
        self.assertIsNotNone(proposal)
        self.assertIn("(/ 7 160)", drealObj(proposal))
        verifier = z3.Solver()
        verifier.add(z3Obj(proposal))
        verifier.add(z3.Or(z3Obj(end) != z3.RealVal("7/160"), z3Obj(jump) != z3Obj(end)))
        self.assertEqual(verifier.check(), z3.unsat)
        self.assertEqual(solver.scenario_model()[1], choices)
        solver.pop()
        self.assertEqual(solver.check(), SolverStatus.SAT)
        self.assertNotIn(end, solver.scenario_model()[2])

    def test_empty_grid_intersection_leaves_satisfiable_scenario(self):
        solver = Z3IncrementalSolver()
        start, arrival, end = (Real(f"tau_{index}") for index in range(3))
        solver.add(Eq(start, RealVal("0")))
        path = And([
            Gt(arrival, RealVal("0")), Lt(arrival, RealVal("0.01")), Eq(arrival, end),
        ])
        self.assertIsNone(solver.propose_reach_times(
            1, 1, And([Eq(start, RealVal("0")), path])
        ))
        solver.add(path)
        self.assertEqual(solver.check(), SolverStatus.SAT)


if __name__ == "__main__":
    unittest.main()
