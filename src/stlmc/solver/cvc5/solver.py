import multiprocessing
import signal
import threading
import time
from queue import Empty

import cvc5

from ...constraints.translation import polynomial_ode_solution_cache
from ...utils.smt2_output import is_enabled, write_smt2
from ...utils.statistics import query_size
from ..common.job import SolverJob
from ..common.result import SolveResult, SolverStatus
from ..common.solver import JobSolver
from .converter import CVC5Converter
from .eval import CVC5Evaluator, _assignment_value


def _new_solver(logic):
    solver = cvc5.Solver()
    # OR flow invariants retain universal time quantification.
    solver.setLogic(logic[3:] if logic.startswith("QF_") else logic)
    solver.setOption("produce-models", "true")
    return solver


def _solve(const, logic):
    solver = _new_solver(logic)
    converter = CVC5Converter(solver)
    solver.assertFormula(converter.convert(const))
    status = solver.checkSat()
    if status.isSat():
        assignments = {
            variable: _assignment_value(term, solver.getValue(term))
            for variable, term in converter.variables.items()
        }
        return SolverStatus.SAT, assignments, None
    if status.isUnsat():
        return SolverStatus.UNSAT, {}, None
    return SolverStatus.UNKNOWN, {}, "CVC5 returned unknown"


@polynomial_ode_solution_cache()
def _parallel_cvc5_solve(const, logic, result_queue):
    try:
        result_queue.put(_solve(const, logic))
    except Exception as error:
        result_queue.put((
            SolverStatus.UNKNOWN, {}, "CVC5 worker error: {}".format(error)
        ))


class CVC5Solver(JobSolver):
    def submit(self, const, on_complete=None, query_name=""):
        job = SolverJob(on_complete)
        formula_size = query_size(const, enabled=self.collect_query_size)
        logic = self.config.get_section("cvc5").get_value("logic").upper()
        logic = logic[3:] if logic.startswith("QF_") else logic
        if is_enabled(self.config):
            solver = _new_solver(logic)
            converter = CVC5Converter(solver)
            assertion = converter.convert(const)
            sort_names = {"bool": "Bool", "int": "Int", "real": "Real"}
            lines = ["(set-logic {})".format(logic)]
            for variable in sorted(converter.variables, key=lambda item: item.id):
                lines.append("(declare-fun {} () {})".format(
                    variable.id, sort_names[variable.type]
                ))
            lines.extend([
                "(assert {})".format(assertion), "(check-sat)", "(get-model)",
            ])
            write_smt2(self.config, "cvc5", query_name, "\n".join(lines) + "\n")

        result_queue = multiprocessing.Queue()
        start_time = time.monotonic()
        process = multiprocessing.Process(
            target=_parallel_cvc5_solve, args=(const, logic, result_queue)
        )
        previous_sigint = None
        if hasattr(signal, "SIGINT"):
            previous_sigint = signal.signal(signal.SIGINT, signal.SIG_IGN)
        try:
            process.start()
        finally:
            if previous_sigint is not None:
                signal.signal(signal.SIGINT, previous_sigint)

        def collect_result():
            process.join()
            try:
                result, assignments, error = result_queue.get(timeout=0.2)
            except Empty:
                result, assignments = SolverStatus.UNKNOWN, {}
                error = "CVC5 worker exited with {}".format(process.exitcode)
            job.complete(SolveResult(
                result, CVC5Evaluator(assignments),
                time.monotonic() - start_time, error, formula_size,
            ))
            result_queue.close()

        collector = threading.Thread(target=collect_result, daemon=True)
        job.set_worker(process, completion_worker=collector)
        collector.start()
        return job
