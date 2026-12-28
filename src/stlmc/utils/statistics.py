"""Formula size statistics for bound summaries and individual solver queries."""

from ..constraints.analysis import size_of_tree


def query_size(formula, *, enabled: bool) -> int:
    """Return the submitted tree size, or the SolveResult sentinel if disabled."""
    return size_of_tree(formula) if enabled else 0


class BoundStatistics:
    """Accumulate the largest encoding for each reported bound of one goal."""

    def __init__(self, *, enabled: bool):
        self.enabled = enabled
        self._maximum = None
        self._shared = 0
        # The two-step prefix has one And node for each of the model, STL
        # and STL timing conjunctions. Their children are appended by depth.
        self._prefix = 3

    def extend_two_step(self, model, stl, timing, ordering, partition):
        """Count only the new depth, retaining the existing const-size metric."""
        if not self.enabled:
            return
        current = size_of_tree(stl) + size_of_tree(timing)
        self._prefix += size_of_tree(model) + current
        # The original metric includes the current STL and timing constraints
        # both in the prefix and as separate components of the depth check.
        self._shared = self._prefix + current + size_of_tree(ordering) + size_of_tree(partition)

    def record_check(self, formula):
        if self.enabled:
            self._maximum = max(self._maximum or 0, self._shared + size_of_tree(formula))

    def finish_bound(self) -> int | None:
        # A regular reach check and its deadline check can span two depths.
        # Only reset the maximum once both have contributed to the same bound.
        maximum = self._maximum
        self._maximum = None
        return maximum
