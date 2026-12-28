# Some native builds crash at process teardown if the Yices binding is first
# initialized after the CVC5 extension. Yices remains optional.
try:
    from ..availability import load_yices_binding
    load_yices_binding()
except Exception:
    pass

from .converter import CVC5Converter, cvc5Obj
from .eval import CVC5Evaluator
from .incremental import CVC5IncrementalSolver
from .solver import CVC5Solver, _solve


CVC5Assignment = CVC5Evaluator
CVC5FormulaSolver = CVC5IncrementalSolver

__all__ = [
    "CVC5Converter", "CVC5Evaluator", "CVC5IncrementalSolver", "CVC5Solver",
    "CVC5FormulaSolver", "CVC5Assignment", "cvc5Obj",
]
