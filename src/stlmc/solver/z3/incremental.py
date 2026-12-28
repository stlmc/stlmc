from fractions import Fraction
from itertools import count

import z3

from ...constraints.analysis import get_vars
from ...constraints.constraints import And, Bool, Div, Eq, Formula, Int, Real, RealVal
from ...exceptions import NotSupportedError
from ...utils.interrupt import raise_if_interrupted
from ..common.incremental import IncrementalSolver
from ..common.result import SolverStatus
from .converter import Z3Converter
from .eval import Z3Evaluator


_tracking_symbols = count()


class Z3IncrementalSolver(IncrementalSolver):
    """Incremental Z3 adapter whose public API only accepts STLmc formulas."""

    def __init__(self, logic="QF_LRA"):
        self.logic = logic
        self._converter = Z3Converter()
        self._solver = z3.SolverFor(logic)
        self._assertions = []
        self._tracked = {}
        self._track_guards = {}
        self._scopes = []
        self._status = None
        self._variables = set()

    def conversion_scope(self, clauses):
        return self._converter.conversion_scope(clauses)

    def add(self, formula):
        raise_if_interrupted()
        self._assertions.append(formula)
        self._solver.add(self._converter.convert(formula))
        self._variables.update(get_vars(formula))
        self._status = None

    def push(self):
        raise_if_interrupted()
        self._scopes.append((len(self._assertions), set(self._tracked), set(self._variables)))
        self._solver.push()
        self._status = None

    def pop(self):
        raise_if_interrupted()
        assertion_size, track_ids, variables = self._scopes.pop()
        del self._assertions[assertion_size:]
        self._tracked = {
            key: value for key, value in self._tracked.items()
            if key in track_ids
        }
        self._track_guards = {k: v for k, v in self._track_guards.items() if k in track_ids}
        self._solver.pop()
        self._variables = variables
        self._status = None

    def check(self):
        raise_if_interrupted()
        self._status = None
        result = self._solver.check()
        raise_if_interrupted()
        if result == z3.sat:
            self._status = SolverStatus.SAT
        elif result == z3.unsat:
            self._status = SolverStatus.UNSAT
        else:
            self._status = SolverStatus.UNKNOWN
        return self._status

    def model(self):
        if self._status != SolverStatus.SAT:
            raise ValueError("model requires a SAT check")
        model = Z3Evaluator(self._solver.model(), converter=self._converter)
        return Z3Evaluator(
            model._z3_model, {v: model.eval(v) for v in self._variables},
            converter=self._converter,
        )

    def scenario_model(self):
        if self._status != SolverStatus.SAT:
            raise ValueError("model requires a SAT check")
        model = Z3Evaluator(self._solver.model(), converter=self._converter)
        # The scenario uses truth values of arithmetic clauses. Keep the Z3
        # model exact instead of converting its numeric points to STLmc values.
        boolean_values = {
            v: model.eval(v) for v in self._variables if isinstance(v, Bool)
        }
        numeric_variables = {v for v in self._variables if isinstance(v, (Int, Real))}
        return model, boolean_values, numeric_variables

    @staticmethod
    def propose_reach_times(
        bound: int, time_horizon, timing_const: Formula
    ) -> Formula | None:
        """Propose exact grid times for optional native reach validation."""
        raise_if_interrupted()
        try:
            step = Fraction(str(time_horizon)) / 64
            if bound < 0 or step <= 0:
                return None

            converter = Z3Converter()
            optimizer = z3.Optimize()
            optimizer.set(timeout=400)
            optimizer.add(converter.convert(timing_const))

            endpoints = [Real(f"tau_{index}") for index in range(bound + 2)]
            ticks = [z3.FreshInt("reach_time_tick") for _ in endpoints]
            grid_size = z3.RealVal(str(step))
            optimizer.add(*(converter.convert(tau) == tick * grid_size
                            for tau, tick in zip(endpoints, ticks)))
            for left, right in zip(ticks[:-2], ticks[1:-1]):
                optimizer.add(right > left, right - left <= 64)
            optimizer.add(ticks[-1] == ticks[-2])

            # Positive grid size gives times and ticks the same order.
            for tick in (ticks[-1], *ticks[:-1]):
                optimizer.minimize(tick)
            result = optimizer.check()
            raise_if_interrupted()
            if result != z3.sat:
                return None

            model = optimizer.model()
            pins = []
            for tau, tick in zip(endpoints, ticks):
                time_value = model.eval(tick).as_long() * step
                value = RealVal(str(time_value.numerator))
                if time_value.denominator != 1:
                    value = Div(value, RealVal(str(time_value.denominator)))
                pins.append(Eq(tau, value))
            return And(pins)
        except (NotSupportedError, ValueError, z3.Z3Exception):
            return None

    def track(self, formula, track_id):
        raise_if_interrupted()
        if track_id in self._tracked:
            raise ValueError("duplicate active track ID: {}".format(track_id))
        # Integer symbols inhabit a separate Z3 namespace from the string
        # symbols used by STLmc variables. FreshBool's printed name can be
        # reconstructed as a user string symbol, so it is not sufficient.
        guard = z3.Bool(next(_tracking_symbols))
        self._solver.assert_and_track(self._converter.convert(formula), guard)
        self._tracked[track_id] = formula
        self._track_guards[track_id] = guard
        self._variables.update(get_vars(formula))
        self._status = None

    def unsat_core(self):
        if self._status != SolverStatus.UNSAT:
            raise ValueError("unsat_core requires an UNSAT check")
        reverse = {guard.get_id(): key for key, guard in self._track_guards.items()}
        return {reverse[item.get_id()] for item in self._solver.unsat_core()}

    def fork(self):
        result = Z3IncrementalSolver(self.logic)
        for formula in self._assertions:
            result.add(formula)
        for track_id, formula in self._tracked.items():
            result.track(formula, track_id)
        return result
