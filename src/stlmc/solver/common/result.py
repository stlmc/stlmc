from dataclasses import dataclass
from enum import Enum


class SolverStatus(Enum):
    SAT = "sat"
    UNSAT = "unsat"
    UNKNOWN = "unknown"

    @classmethod
    def from_legacy(cls, value):
        if isinstance(value, cls):
            return value
        return {
            "False": cls.SAT,
            "True": cls.UNSAT,
            "Unknown": cls.UNKNOWN,
            "sat": cls.SAT,
            "unsat": cls.UNSAT,
            "unknown": cls.UNKNOWN,
        }.get(value, cls.UNKNOWN)


@dataclass(frozen=True, init=False)
class SolveResult:
    """Backend-neutral result produced by a submitted solver job.

    ``status`` is canonical. The constructor accepts historical truth-valued
    strings and ``result`` exposes them for integrations using the old API.
    ``size`` is zero unless the job solver has ``collect_query_size`` enabled.
    """

    status: SolverStatus
    assignment: object
    elapsed: float = 0.0
    error: str = None
    size: int = 0

    def __init__(self, status, assignment, elapsed=0.0, error=None, size=0):
        object.__setattr__(self, "status", SolverStatus.from_legacy(status))
        object.__setattr__(self, "assignment", assignment)
        object.__setattr__(self, "elapsed", elapsed)
        object.__setattr__(self, "error", error)
        object.__setattr__(self, "size", size)

    @property
    def result(self):
        """Historical truth-valued result retained as a compatibility view."""
        return {
            SolverStatus.SAT: "False",
            SolverStatus.UNSAT: "True",
            SolverStatus.UNKNOWN: "Unknown",
        }[self.status]
