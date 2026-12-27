"""Instantiate declared state domains separately from mode invariants."""

from ..constraints.constraints import And, Real
from ..constraints.range_analysis import analyze_range_conditions
from ..constraints.range_conditions import make_range_conditions


class RangeEncoding:
    """Range constraints shared by a plant and its reachability observer."""

    def __init__(self, ranges, modules, constants):
        self._ranges = tuple(ranges.items())
        self._interior = tuple(
            tuple(
                condition
                for variable, domain in self._ranges
                for condition in analyze_range_conditions(
                    variable, domain, module["flow"], module["inv"], constants,
                )
            )
            for module in modules
        )

    def invariant_conditions(self, module_index):
        """Return unindexed bounds to check throughout this mode's flow."""
        return self._interior[module_index]

    def endpoint_constraints(self, bound):
        # Only these canonical variable comparisons are declaration metadata
        # for dReal. A flow predicate can later contain an arbitrary expression.
        return And([
            condition
            for variable, domain in self._ranges
            for suffix in ("0", "t")
            for condition in make_range_conditions(
                Real(f"{variable.id}_{bound}_{suffix}"), domain, is_range=True,
            )
        ])
