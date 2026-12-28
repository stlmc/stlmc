import cvc5
from cvc5 import Kind

from ..common.incremental import AssumptionIncrementalSolver
from ..common.result import SolverStatus
from .converter import _CVC5IncrementalConverter
from .eval import _CVC5IncrementalEvaluator


class _CVC5NativeState:
    """Release native terms before their solver/manager (cvc5 < 1.4)."""

    def __init__(self, logic):
        self.variables = {}
        self.guards = {}
        self.manager = None
        self.solver = None
        self.manager = cvc5.TermManager()
        self.solver = cvc5.Solver(self.manager)
        self.solver.setLogic(logic[3:] if logic.startswith("QF_") else logic)
        self.solver.setOption("produce-models", "true")

    def __del__(self):
        # Models retain this owner through their converter. No adapter cleanup
        # may clear the cache while such a model is still usable.
        self.variables.clear()
        self.guards.clear()
        self.solver = None
        self.manager = None


class CVC5IncrementalSolver(AssumptionIncrementalSolver):
    """Independent incremental context with assumption-based core extraction."""

    def __init__(self, logic="QF_LRA"):
        self._init_state(logic)
        self._native_state = _CVC5NativeState(logic)
        self._solver.setOption("incremental", "true")
        self._solver.setOption("produce-unsat-assumptions", "true")
        self._converter = _CVC5IncrementalConverter(self._native_state)
        self._native_state.guards = self._tracked_terms

    @property
    def _solver(self):
        return self._native_state.solver

    def pop(self):
        super().pop()
        self._native_state.guards = self._tracked_terms

    def _term(self, formula):
        return self._converter.convert(formula)

    def _assert(self, term):
        self._solver.assertFormula(term)

    def _push(self):
        self._solver.push()

    def _pop(self):
        self._solver.pop()

    def _guard(self, term):
        # mkConst creates a fresh term; its display name is not an identity.
        guard = self._solver.mkConst(self._solver.getBooleanSort())
        self._assert(self._solver.mkTerm(Kind.IMPLIES, guard, term))
        return guard

    def _check(self, assumptions):
        result = (self._solver.checkSatAssuming(*assumptions)
                  if assumptions else self._solver.checkSat())
        if result.isSat():
            return SolverStatus.SAT
        if result.isUnsat():
            return SolverStatus.UNSAT
        return SolverStatus.UNKNOWN

    def _core(self):
        return self._solver.getUnsatAssumptions()

    def model(self):
        self._require_model()
        assignment = _CVC5IncrementalEvaluator(self._converter)
        return _CVC5IncrementalEvaluator(
            self._converter,
            {v: assignment.eval(v) for v in self._active_variables()},
        )
