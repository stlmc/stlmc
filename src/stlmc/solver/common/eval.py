import abc


class Evaluator(abc.ABC):
    """Read variable values from a solver model or a saved assignment."""

    sat_kind = "sat"
    delta = None

    @abc.abstractmethod
    def get_assignments(self):
        pass
