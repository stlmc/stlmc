from weakref import finalize

from yices import Config, Context, Model, Status, Terms, Types

from ..common.incremental import AssumptionIncrementalSolver
from ..common.result import SolverStatus
from .converter import _YicesIncrementalConverter
from .eval import _YicesIncrementalEvaluator


class YicesIncrementalSolver(AssumptionIncrementalSolver):
    """Exact incremental adapter with private unnamed variables and guards."""

    def __init__(self, logic="QF_LRA"):
        self._init_state(logic)
        self._config = Config()
        try:
            self._config.default_config_for_logic(logic)
            self._config.set_config("mode", "push-pop")
            self._context = Context(self._config)
        except BaseException:
            self._config.dispose()
            raise
        self._release = finalize(self, self._dispose_native, self._context, self._config)
        self._converter = _YicesIncrementalConverter()
        self._native_scopes = []

    @staticmethod
    def _dispose_native(context, config):
        try:
            context.dispose()
        finally:
            config.dispose()

    def _term(self, formula):
        return self._converter.convert(formula)

    def _assert(self, term):
        # Virtual descendants must not write into the native parent scope:
        # even redundant extra assertions could change an assumptions core
        # into a background-only conflict that cannot be replayed after pop.
        if self._native_scopes and not self._native_scopes[-1]:
            return
        self._context.assert_formula(term)

    def _push(self):
        # Yices refuses push in its UNSAT state. Descendants only add
        # assertions/assumptions, so they remain UNSAT until this parent scope
        # is removed. Keep their logical scopes without a native push/pop.
        native = self._context.status() != Status.UNSAT
        if native:
            self._context.push()
        self._native_scopes.append(native)

    def _pop(self):
        if self._native_scopes[-1]:
            self._context.pop()
        self._native_scopes.pop()

    def _guard(self, term):
        guard = Terms.new_uninterpreted_term(Types.bool_type())
        self._assert(Terms.implies(guard, term))
        return guard

    def _check(self, assumptions):
        status = (self._context.check_context_with_assumptions(None, assumptions)
                  if assumptions else self._context.check_context())
        if status == Status.SAT:
            return SolverStatus.SAT
        if status == Status.UNSAT:
            return SolverStatus.UNSAT
        return SolverStatus.UNKNOWN

    def _core(self):
        return self._context.get_unsat_core()

    def model(self):
        self._require_model()
        return _YicesIncrementalEvaluator(
            Model.from_context(self._context, 1), self._converter,
            self._active_variables(),
        )
