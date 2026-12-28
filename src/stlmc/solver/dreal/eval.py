from ...constraints.constraints import Bool, BoolVal, Real, RealVal
from ...exceptions import NotSupportedError
from ..common.eval import Evaluator


class DrealInterval(RealVal):
    """A dReal interval box with a midpoint usable by legacy consumers."""

    def __init__(self, lower: str, upper: str):
        self.lower = str(lower).strip()
        self.upper = str(upper).strip()
        midpoint = (float(self.lower) + float(self.upper)) / 2
        # ``format(..., "f")`` defaults to six fractional digits.  A dReal
        # box can be narrower than that, in which case the rounded value may
        # no longer belong to the box it represents.  ``repr`` preserves
        # enough precision to round-trip the computed float.
        super().__init__(repr(midpoint))

    @property
    def midpoint(self) -> str:
        return self.value


class DRealEvaluator(Evaluator):
    def __init__(self, _dreal_model, *, sat_kind="sat", delta=None):
        self._dreal_model = _dreal_model
        self.sat_kind = sat_kind
        self.delta = delta

    # solver_model_to_generalized_model
    def get_assignments(self):
        new_dict = dict()
        for e in self._dreal_model:
            # filter any messages not related to assignment
            if ":" in e and "=" in e:
                [var_decl, value] = e.split("=")
                [var_name, var_type] = var_decl.split(":")
                var_name = var_name.replace(" ", "")
                if "Bool" in var_type:
                    val = ""
                    if "true" in value:
                        val = "True"
                    elif "false" in value:
                        val = "False"
                    else:
                        raise NotSupportedError("cannot make dreal assignment")
                    new_dict[Bool(var_name)] = BoolVal(val)
                else:
                    # assume that dreal only returns real
                    [lower_bound, upper_bound] = str(value).replace("[", "").replace("]", "").split(",")
                    # Preserve dReal's box.  Existing numerical consumers use
                    # ``value`` (the midpoint), while validators can inspect
                    # the original lower/upper bounds.
                    new_dict[Real(var_name)] = DrealInterval(
                        lower_bound, upper_bound
                    )
        return new_dict


DrealAssignment = DRealEvaluator
