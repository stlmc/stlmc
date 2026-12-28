import os
import shutil

from ..exceptions import SolverUnavailableError
from .availability import find_dreal


class SolverFactory:
    def generate_core_solver_factory(self):
        """Select the core backend independently of scenario enumeration."""
        return SolverFactory.generate_incremental_solver_factory(self, role="core")

    def generate_incremental_solver_factory(self, backend=None, role="scenario"):
        """Return the internal exact-theory solver adapter factory."""
        if role not in ("scenario", "core"):
            raise ValueError("unknown internal solver role: {}".format(role))
        backend = (backend or os.environ.get(
            "STLMC_{}_SOLVER".format(role.upper()), "z3"
        )).strip().lower()
        adapters = {
            "z3": ("z3", "Z3IncrementalSolver"),
            "yices": ("yices", "YicesIncrementalSolver"),
            "cvc5": ("cvc5", "CVC5IncrementalSolver"),
        }
        if backend not in adapters:
            raise SolverUnavailableError(
                "unknown internal {} solver: {}".format(role, backend)
            )
        try:
            from importlib import import_module
            module, name = adapters[backend]
            return getattr(import_module(".{}".format(module), __package__), name)
        except Exception as error:
            raise SolverUnavailableError(
                "{} is unavailable for {} solving ({}). Run: stlmc-installer install --solver {}".format(
                    backend, role, error, backend
                )
            ) from error

    def generate_formula_solver_factory(self, backend=None, role="scenario"):
        """Compatibility entry point for existing scenario factory overrides."""
        return self.generate_incremental_solver_factory(backend, role)

    def generate_solver(self, config):
        common_section = config.get_section("common")
        solver_type = common_section.get_value("solver")
        if solver_type == 'z3':
            try:
                from .z3 import Z3Solver
            except Exception as error:
                raise SolverUnavailableError(
                    "Z3 is unavailable. Run: stlmc-installer install --solver z3"
                ) from error
            return Z3Solver(config)
        elif solver_type == 'dreal':
            dreal_section = config.get_section("dreal")
            executable = dreal_section.get_value("executable-path")
            if executable == "dReal":
                executable = find_dreal() or executable
            elif not os.path.dirname(executable):
                executable = shutil.which(executable) or executable
            if not os.path.isfile(executable) or not os.access(executable, os.X_OK):
                raise SolverUnavailableError(
                    "dReal executable was not found or is not executable: {}. "
                    "Run: stlmc-installer install --solver dreal, or pass "
                    "-executable-path /path/to/dReal".format(executable)
                )
            dreal_section.set_value("executable-path", executable)
            from .dreal.runtime import validate_dreal_runtime
            validate_dreal_runtime(executable)
            from .dreal import dRealSolver
            return dRealSolver(config)
        elif solver_type == 'yices':
            try:
                from .yices import YicesSolver
            except Exception as error:
                raise SolverUnavailableError(
                    "Yices is unavailable ({}). Run: stlmc-installer install --solver yices".format(error)
                ) from error
            return YicesSolver(config)
        elif solver_type == 'cvc5':
            try:
                from .cvc5 import CVC5Solver
            except Exception as error:
                raise SolverUnavailableError(
                    "CVC5 is unavailable. Run: stlmc-installer install --solver cvc5"
                ) from error
            return CVC5Solver(config)
        raise SolverUnavailableError(
            "unknown solver: {}".format(solver_type)
        )
