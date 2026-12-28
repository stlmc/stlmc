"""Select arithmetic predicates for the models of one scenario search."""

from collections.abc import Iterable, Set
from functools import cached_property

from ..constraints.analysis import get_vars
from ..constraints.constraints import Eq, Formula, Variable


class ArithmeticClausePlan:
    """Reuse clause dependencies and selection while the clause trees are fixed."""

    def __init__(self, clauses: Iterable[Formula]):
        # Retain the original objects and order for core tracking.
        self.clauses = tuple(clauses)
        self._numeric_variables: frozenset[Variable] | None = None
        self._selected: tuple[Formula, ...] = ()

    @cached_property
    def _dependencies(self):
        # A search with no SAT candidate never needs to walk the clauses.
        return tuple(get_vars(atom) for atom in self.clauses)

    def evaluate(self, numeric_variables: Set[Variable], model) -> list[Eq]:
        """Evaluate eligible predicates anew for every candidate model."""
        if self._numeric_variables != numeric_variables:
            self._selected = tuple(
                atom for atom, variables in zip(self.clauses, self._dependencies)
                if not variables.isdisjoint(numeric_variables)
            )
            # Some backends can change the active variables between models.
            self._numeric_variables = frozenset(numeric_variables)
        return [Eq(atom, model.eval(atom)) for atom in self._selected]
