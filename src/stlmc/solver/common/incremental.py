import abc
from abc import ABC
from contextlib import nullcontext

from ...constraints.analysis import get_vars
from ...constraints.constraints import Bool, BoolVal, Int, Real
from ...utils.interrupt import raise_if_interrupted
from .result import SolverStatus


class IncrementalSolver(ABC):
    """Backend-neutral incremental solver over STLmc Formula objects.

    Track IDs are unique within active scopes; reuse after pop is allowed.
    Models expose active formula variables and exact eval values, not private
    guards. fork() copies active assertions and tracks into a new flat scope.
    Native model handles are intended for use before the next solver mutation.
    """

    def conversion_scope(self, clauses):
        """Allow reuse of translations while these clause trees stay unchanged."""
        return nullcontext()

    @abc.abstractmethod
    def add(self, formula):
        pass

    @abc.abstractmethod
    def push(self):
        pass

    @abc.abstractmethod
    def pop(self):
        pass

    @abc.abstractmethod
    def check(self) -> SolverStatus:
        pass

    @abc.abstractmethod
    def model(self):
        pass

    def scenario_model(self):
        """Return an evaluable model, Boolean values, and numeric variables."""
        model = self.model()
        boolean_values = {}
        numeric_variables = set()
        for variable, value in model.get_assignments().items():
            if isinstance(variable, Bool) and isinstance(value, BoolVal):
                boolean_values[variable] = value
            else:
                assert isinstance(variable, (Int, Real))
                numeric_variables.add(variable)
        return model, boolean_values, numeric_variables

    @abc.abstractmethod
    def track(self, formula, track_id: str):
        pass

    @abc.abstractmethod
    def unsat_core(self):
        pass

    @abc.abstractmethod
    def fork(self):
        pass


class AssumptionIncrementalSolver(IncrementalSolver):
    """Native hooks use private guard terms, never user-visible symbols.

    Track IDs must be unique while active. A fork is an independent, flat
    snapshot of all active ordinary and tracked assertions, without scopes.
    """

    def _init_state(self, logic):
        self.logic = logic
        self._assertions = []
        self._tracked = {}
        self._tracked_terms = {}
        self._scopes = []
        self._status = None

    def add(self, formula):
        raise_if_interrupted()
        self._assert(self._term(formula))
        self._assertions.append(formula)
        self._status = None

    def push(self):
        raise_if_interrupted()
        self._push()
        self._scopes.append((len(self._assertions), set(self._tracked)))
        self._status = None

    def pop(self):
        raise_if_interrupted()
        size, ids = self._scopes[-1]
        self._pop()
        self._scopes.pop()
        del self._assertions[size:]
        self._tracked = {k: v for k, v in self._tracked.items() if k in ids}
        self._tracked_terms = {k: v for k, v in self._tracked_terms.items() if k in ids}
        self._status = None

    def track(self, formula, track_id):
        raise_if_interrupted()
        if track_id in self._tracked:
            raise ValueError("duplicate active track ID: {}".format(track_id))
        guard = self._guard(self._term(formula))
        self._tracked[track_id] = formula
        self._tracked_terms[track_id] = guard
        self._status = None

    def check(self):
        raise_if_interrupted()
        self._status = None
        self._status = self._check(list(self._tracked_terms.values()))
        raise_if_interrupted()
        return self._status

    def unsat_core(self):
        if self._status != SolverStatus.UNSAT:
            raise ValueError("unsat_core requires an UNSAT check")
        reverse = {term: key for key, term in self._tracked_terms.items()}
        return {reverse[term] for term in self._core()}

    def _active_variables(self):
        variables = set()
        for formula in self._assertions + list(self._tracked.values()):
            variables.update(get_vars(formula))
        return variables

    def _require_model(self):
        if self._status != SolverStatus.SAT:
            raise ValueError("model requires a SAT check")

    def fork(self):
        result = type(self)(self.logic)
        for formula in self._assertions:
            result.add(formula)
        for track_id, formula in self._tracked.items():
            result.track(formula, track_id)
        return result
