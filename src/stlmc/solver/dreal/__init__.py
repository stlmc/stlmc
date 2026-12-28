"""dReal solver support with lazy public imports."""

from importlib import import_module


_EXPORTS = {
    "DRealConverter": ".converter",
    "DRealEvaluator": ".eval",
    "DrealAssignment": ".eval",
    "DrealInterval": ".eval",
    "check_os": ".runtime",
    "dRealSolver": ".solver",
    "drealObj": ".converter",
    "get_dreal_solver_args": ".options",
}


__all__ = list(_EXPORTS)


def __getattr__(name):
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    value = getattr(import_module(_EXPORTS[name], __name__), name)
    globals()[name] = value
    return value
