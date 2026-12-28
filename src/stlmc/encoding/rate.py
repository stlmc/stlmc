"""Necessary endpoint equations for two-step scenario enumeration."""

from ..constraints.constraints import Add, And, Eq, Implies, Mul, Real, RealVal, Sub
from ..constraints.rate_analysis import analyze_constant_rates


def _equalities(rates, bound):
    duration = Sub(Real(f"tau_{bound + 1}"), Real(f"tau_{bound}"))
    return And([
        Eq(Real(f"{variable.id}_{bound}_t"),
           Add(Real(f"{variable.id}_{bound}_0"), Mul(rate, duration)))
        for variable, rate in rates.items()
    ])


class RateEncoding:
    """Analyze each flow once, then instantiate the rates at each depth."""

    def __init__(self, modules, constants):
        self._rates = analyze_constant_rates(modules, constants)

    @property
    def has_common_rates(self):
        return bool(self._rates.common)

    @property
    def has_rates(self):
        return self.has_common_rates or bool(self._rates.per_mode)

    def common_constraints(self, bound):
        """Unconditional equations also used by the reach timing proposal."""
        return _equalities(self._rates.common, bound)

    def mode_constraints(self, bound):
        # Mode predicates may overlap. Only the selected flow determines the rate.
        mode = Real(f"currentMode_{bound}")
        return And([
            Implies(Eq(mode, RealVal(str(index))), _equalities(rates, bound))
            for index, rates in self._rates.per_mode.items()
        ])

    def segment_constraints(self, bound):
        if not self._rates.per_mode:
            return self.common_constraints(bound)
        if not self.has_common_rates:
            return self.mode_constraints(bound)
        return And([self.common_constraints(bound), self.mode_constraints(bound)])
