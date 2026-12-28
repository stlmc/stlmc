import multiprocessing
import signal
import threading
import time
from queue import Empty

import z3

from ...constraints.translation import polynomial_ode_solution_cache
from ...utils.smt2_output import is_enabled, write_smt2
from ...utils.statistics import query_size
from ..common.job import SolverJob
from ..common.result import SolveResult, SolverStatus
from ..common.solver import JobSolver
from .converter import Z3Converter
from .eval import Z3Evaluator


class Z3Solver(JobSolver):
    def __init__(self, config=None):
        JobSolver.__init__(self, config)
        self._logic_dict = dict()
        self._logic_dict["QF_NRA"] = "NRA"
        self._logic_dict["QF_LRA"] = "LRA"
        self._logic = "NRA"

    def _set_logic(self, logic_name: str):
        self._logic = (self._logic_dict[logic_name.upper()] if logic_name.upper() in self._logic_dict else "NRA")

    def submit(self, const, on_complete=None, query_name=""):
        job = SolverJob(on_complete)
        formula_size = query_size(const, enabled=self.collect_query_size)
        self._set_logic(self.config.get_section("z3").get_value("logic"))
        if is_enabled(self.config):
            dump_solver = z3.SolverFor(self._logic)
            dump_solver.add(Z3Converter().convert(const))
            write_smt2(self.config, "z3", query_name, dump_solver.to_smt2())
        result_queue = multiprocessing.Queue()
        start_time = time.monotonic()
        proc = multiprocessing.Process(
            target=_parallel_z3_solve,
            args=(const, self._logic, result_queue),
        )
        previous_sigint = None
        if hasattr(signal, "SIGINT"):
            previous_sigint = signal.signal(signal.SIGINT, signal.SIG_IGN)
        try:
            proc.start()
        finally:
            if previous_sigint is not None:
                signal.signal(signal.SIGINT, previous_sigint)

        def collect_result():
            proc.join()
            try:
                result, assignments, error_message = result_queue.get(timeout=0.2)
            except Empty:
                result = SolverStatus.UNKNOWN
                assignments = dict()
                error_message = "parallel Z3 worker exited with {}".format(proc.exitcode)
            elapsed = time.monotonic() - start_time
            job.complete(SolveResult(
                result, Z3Evaluator(assignments=assignments),
                elapsed, error_message, formula_size,
            ))
            result_queue.close()

        collector = threading.Thread(target=collect_result, daemon=True)
        job.set_worker(proc, completion_worker=collector)
        collector.start()
        return job


@polynomial_ode_solution_cache()
def _parallel_z3_solve(const, logic, result_queue):
    """Solve in an isolated process because Z3's global context is not thread-safe."""
    try:
        solver = z3.SolverFor(logic)
        solver.add(Z3Converter().convert(const))
        status = solver.check()
        if status == z3.sat:
            result_queue.put((
                SolverStatus.SAT,
                Z3Evaluator(solver.model()).get_assignments(), None,
            ))
        elif status == z3.unsat:
            result_queue.put((SolverStatus.UNSAT, dict(), None))
        else:
            result_queue.put((SolverStatus.UNKNOWN, dict(),
                              "Z3 returned unknown: {}".format(solver.reason_unknown())))
    except Exception as error:
        result_queue.put((
            SolverStatus.UNKNOWN, dict(),
            "parallel Z3 worker error: {}".format(error),
        ))
