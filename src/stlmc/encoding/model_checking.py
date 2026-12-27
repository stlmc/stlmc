from ..constraints.translation import polynomial_ode_solution_cache
from ..execution.runner import Algorithm


class ModelCheckingAlgorithm(Algorithm):
    """Compose discrete path exploration with a continuous solving engine."""

    def __init__(self, continuous_solving):
        self.continuous_solving = continuous_solving

    @property
    def runner(self):
        return getattr(self.continuous_solving, "runner", None)

    def set_debug(self, msg: str):
        self.continuous_solving.set_debug(msg)

    @polynomial_ode_solution_cache()
    def run(self, model, goal, prop_dict, config, solver, printer):
        return self.continuous_solving.run(
            model, goal, prop_dict, config, solver, printer
        )
