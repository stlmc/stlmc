import re
import time

from yices import Config, Context, Model, Status, Terms

from ...exceptions import NotSupportedError, SolverUnavailableError
from ...utils.smt2_output import is_enabled, write_smt2
from ...utils.statistics import query_size
from ..common.job import SolverJob, ThreadWorker
from ..common.result import SolveResult, SolverStatus
from ..common.solver import JobSolver
from .converter import YicesConverter, _query_variables
from .eval import YicesEvaluator


def validate_yices_configuration(config):
    """Reject unsupported native execution modes before starting workers."""
    from yices import Yices

    common = config.get_section("common")
    parallel = str(common.get_value("parallel")).lower() == "true"
    if parallel and not Yices.is_thread_safe():
        raise SolverUnavailableError(
            "parallel Yices execution requires a thread-safe native library "
            "(including parallel-core=1). Run: stlmc-installer install --solver yices "
            "--build --thread-safe, or set common.parallel = false"
        )
    logic = config.get_section("yices").get_value("logic").upper()
    if logic in ("QF_NRA", "NRA", "QF_NIA", "NIA") and not Yices.has_mcsat():
        raise SolverUnavailableError(
            "Yices logic {} requires MCSAT, but the loaded library has no MCSAT. "
            "Run: stlmc-installer install --solver yices --build "
            "(omit --without-mcsat); use --thread-safe as well for parallel execution".format(logic)
        )


class YicesSolver(JobSolver):
    def __init__(self, config=None):
        if config is not None:
            validate_yices_configuration(config)
        JobSolver.__init__(self, config)
        self._logic_list = ["QF_LRA", "QF_NRA"]
        self._logic = "QF_NRA"

    def _set_logic(self, logic_name: str):
        self._logic = (logic_name.upper() if logic_name.upper() in self._logic_list else 'QF_NRA')

    def _write_query(self, consts, variables, query_name):
        if not is_enabled(self.config):
            return
        sort_names = {"bool": "Bool", "int": "Int", "real": "Real"}
        variables = sorted(variables, key=lambda variable: (variable.id, variable.type))
        names = {}
        for variable in variables:
            name = variable.id
            if not re.fullmatch(r"[A-Za-z~!@$%^&*_+=<>.?/\-][A-Za-z0-9~!@$%^&*_+=<>.?/\-]*", name):
                if "|" in name or "\\" in name:
                    raise NotSupportedError("cannot export SMT2 symbol: {}".format(name))
                name = "|{}|".format(name)
            names[variable.id] = name
        lines = ["(set-logic {})".format(self._logic)]
        for variable in variables:
            lines.append("(declare-fun {} () {})".format(
                names[variable.id], sort_names[variable.type]
            ))
        for const in consts:
            # Yices accepts generated names containing braces/commas that
            # SMT-LIB requires to be quoted. Replace whole tokens only.
            const = re.sub(r"[^\s()]+", lambda match: names.get(
                match.group(0), match.group(0)), const)
            lines.append("(assert {})".format(const))
        lines.extend(["(check-sat)", "(get-model)"])
        write_smt2(
            self.config, "yices", query_name, "\n".join(lines) + "\n"
        )

    def submit(self, const, on_complete=None, query_name=""):
        validate_yices_configuration(self.config)
        job = SolverJob(on_complete)
        formula_size = query_size(const, enabled=self.collect_query_size)
        converter = YicesConverter()
        logic = self.config.get_section("yices").get_value("logic")
        self._set_logic(logic)
        if is_enabled(self.config):
            # Collect symbols from the actual lowering, not the raw tree:
            # Integral is a structural marker, and lowering introduces clocks
            # and mode variables absent from get_vars(raw_constraint).
            variables = set()
            token = _query_variables.set(variables)
            try:
                query = converter.convert(const)
            finally:
                _query_variables.reset(token)
            self._write_query([query], variables, query_name)
        worker = ThreadWorker()
        start_time = time.monotonic()

        def check_sat():
            error_message = None
            try:
                logic = self.config.get_section("yices").get_value("logic").upper()
                cfg = Config()
                cfg.default_config_for_logic(logic)
                ctx = Context(cfg)
                ctx.assert_formulas([Terms.parse_term(converter.convert(const))])
                status = ctx.check_context()
                if status == Status.SAT:
                    result = SolverStatus.SAT
                    assignment = YicesEvaluator(Model.from_context(ctx, 1))
                elif status == Status.UNSAT:
                    result = SolverStatus.UNSAT
                    assignment = YicesEvaluator(None)
                else:
                    result = SolverStatus.UNKNOWN
                    assignment = YicesEvaluator(None)
                    error_message = "Yices returned {}".format(status)
                ctx.dispose()
                cfg.dispose()
            except Exception as error:
                result = SolverStatus.UNKNOWN
                assignment = YicesEvaluator(None)
                error_message = "parallel Yices worker error: {}".format(error)
            finally:
                elapsed = time.monotonic() - start_time
                worker.finish()
                # Completion must always be reported so the runner can release
                # its capacity token, including when cancellation won the race.
                job.complete(SolveResult(
                    result, assignment, elapsed, error_message,
                    formula_size,
                ))

        job.set_worker(worker, kind="thread")
        worker.start(check_sat)
        return job
