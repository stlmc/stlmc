"""Public solver package boundaries and model conversion."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from stlmc.constraints.constraints import Bool, Not
from stlmc.solver.common import Converter, Evaluator, IncrementalSolver, SolverStatus
from stlmc.solver.factory import SolverFactory


class SolverPackageTest(unittest.TestCase):
    def test_discovery_and_dreal_probe_do_not_load_native_solvers(self):
        script = """
import sys
from stlmc.solver.factory import SolverFactory
from stlmc.solver.common import Converter, Evaluator
from stlmc.solver.dreal.runtime import validate_dreal_runtime
for name in ("z3", "cvc5", "yices"):
    assert name not in sys.modules, name
    assert "stlmc.solver." + name not in sys.modules, name
assert "stlmc.solver.dreal.solver" not in sys.modules
"""
        subprocess.run([sys.executable, "-c", script], cwd=ROOT, check=True)

    def test_incremental_model_and_solver_share_conversion(self):
        from stlmc.solver.z3 import Z3Converter, Z3FormulaSolver, Z3IncrementalSolver

        adapter = SolverFactory().generate_incremental_solver_factory("z3")
        self.assertIs(adapter, Z3IncrementalSolver)
        self.assertIs(adapter, Z3FormulaSolver)
        solver = adapter()
        self.assertIsInstance(solver, IncrementalSolver)
        self.assertIsInstance(solver._converter, Converter)
        self.assertIsInstance(solver._converter, Z3Converter)
        flag = Bool("flag")
        solver.add(flag)
        self.assertIs(solver.check(), SolverStatus.SAT)
        for model in (solver.model(), solver.scenario_model()[0]):
            self.assertIsInstance(model, Evaluator)
            self.assertIs(model._converter, solver._converter)
            self.assertEqual(model.eval(Not(flag)).value, "False")
        self.assertIsNot(solver.fork()._converter, solver._converter)
