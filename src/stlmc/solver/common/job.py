import subprocess
import threading
from contextvars import copy_context

from .result import SolveResult


class SolverJob:
    """A cancellable solver submission shared by sequential and parallel use."""

    def __init__(self, on_complete=None):
        self._done = threading.Event()
        self._result = None
        self._worker = None
        self._on_complete = on_complete
        self.worker_kind = "process"
        self.process_group = False
        self.completion_worker = None
        self.scenario = None
        self.scenario_count = 1

    def set_worker(self, worker, *, kind="process", process_group=False,
                   completion_worker=None):
        self._worker = worker
        self.worker_kind = kind
        self.process_group = process_group
        self.completion_worker = completion_worker

    @property
    def pid(self):
        return getattr(self._worker, "pid", None)

    def complete(self, result: SolveResult):
        if self._done.is_set():
            return
        self._result = result
        self._done.set()
        if self._on_complete is not None:
            self._on_complete(result, self)

    def done(self):
        return self._done.is_set()

    def result(self, timeout=None):
        if not self._done.wait(timeout):
            raise TimeoutError("solver job timed out")
        return self._result

    def poll(self):
        if self._worker is None:
            return None
        if hasattr(self._worker, "poll"):
            return self._worker.poll()
        if hasattr(self._worker, "is_alive"):
            return None if self._worker.is_alive() else getattr(
                self._worker, "exitcode", 0
            )
        return 0 if self._done.is_set() else None

    def terminate(self):
        if self._worker is not None and hasattr(self._worker, "terminate"):
            self._worker.terminate()

    def kill(self):
        if self._worker is None:
            return
        if hasattr(self._worker, "kill"):
            self._worker.kill()
        elif hasattr(self._worker, "terminate"):
            self._worker.terminate()

    def wait(self, timeout=None):
        if self._worker is None:
            return 0
        if hasattr(self._worker, "wait"):
            return self._worker.wait(timeout=timeout)
        if hasattr(self._worker, "join"):
            self._worker.join(timeout=timeout)
            if self._worker.is_alive():
                raise subprocess.TimeoutExpired("solver worker", timeout)
            return getattr(self._worker, "exitcode", 0)
        return 0


class ThreadWorker:
    """Small process-like wrapper used by in-process parallel SMT workers."""

    def __init__(self):
        self._done = threading.Event()
        self._thread = None

    def start(self, target):
        # Carry the verification context into solver-side encoding.
        self._thread = threading.Thread(target=copy_context().run, args=(target,), daemon=True)
        self._thread.start()

    def finish(self):
        self._done.set()

    def poll(self):
        return 0 if self._done.is_set() else None

    def is_alive(self):
        return not self._done.is_set()

    def terminate(self):
        # Python threads cannot be forcefully stopped; retain this process-like
        # method so SolverJob can handle thread and process workers uniformly.
        pass

    def kill(self):
        self.terminate()

    def wait(self, timeout=None):
        if not self._done.wait(timeout):
            raise subprocess.TimeoutExpired("SMT worker", timeout)
        return 0
