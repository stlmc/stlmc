import abc
import time
from abc import ABC
from contextlib import nullcontext

from ...objects.configuration import Configuration
from .result import SolveResult


class JobSolver(ABC):
    """Solver whose single execution primitive is a cancellable job."""

    def __init__(self, config=None):
        self.config = config if config is not None else Configuration()
        # Opt in before submission to populate SolveResult.size independently
        # of the CLI's per-bound verbose output.
        self.collect_query_size = False

    def shared_formula_scope(self, formula):
        """Allow reuse of a fixed conjunct while enumerating a batch sequence."""
        return nullcontext()

    def solve(self, all_consts=None, timeout=None, query_name=""):
        if all_consts is None:
            raise ValueError("solve requires a formula")
        job = self.submit(all_consts, query_name=query_name)
        from ...utils.interrupt import raise_if_interrupted
        from ...execution.cleanup import terminate_workers
        deadline = None if timeout is None else time.monotonic() + timeout
        try:
            while True:
                raise_if_interrupted()
                remaining = None if deadline is None else max(0, deadline-time.monotonic())
                try:
                    result = job.result(0.1 if remaining is None else min(0.1, remaining))
                    raise_if_interrupted()
                    return result
                except TimeoutError:
                    if deadline is not None and time.monotonic() >= deadline:
                        terminate_workers([job], 0)
                        return SolveResult("Unknown", None, error="solver job timed out")
        except BaseException:
            terminate_workers([job], 3)
            raise

    @abc.abstractmethod
    def submit(self, const, on_complete=None, query_name=""):
        """Start a solve and call ``on_complete(result, worker)`` exactly once."""
        pass
