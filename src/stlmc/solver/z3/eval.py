import z3

from ...constraints.constraints import Bool, BoolVal, Int, IntVal, Real, RealVal
from ...exceptions import NotSupportedError
from ..common.eval import Evaluator
from .converter import Z3Converter


class Z3Evaluator(Evaluator):
    def __init__(self, z3_model=None, assignments=None, *, converter=None):
        self._converter = converter if converter is not None else Z3Converter()
        self._z3_model = z3_model
        self._assignments = assignments

    def get_assignments(self):
        if self._assignments is not None:
            return self._assignments
        if self._z3_model is None:
            return dict()
        new_dict = dict()
        op_var_dict = {'bool': Bool, 'int': Int, 'real': Real}
        op_dict = {'bool': BoolVal, 'int': IntVal, 'real': RealVal}
        for d in self._z3_model.decls():
            var_type_str = str(d.range()).lower()
            new_var = op_var_dict[var_type_str](d.name())
            z3_val = self._z3_model[d]
            new_dict[new_var] = op_dict[var_type_str](str(z3_val).replace("?", ""))
        return new_dict

    def eval(self, const):
        if self._z3_model is None:
            raise NotSupportedError("Z3 has no model")
        value = self._z3_model.eval(self._converter.convert(const), model_completion=True)
        if z3.is_true(value):
            return BoolVal("True")
        if z3.is_false(value):
            return BoolVal("False")
        if z3.is_int_value(value):
            return IntVal(str(value))
        if z3.is_rational_value(value):
            return RealVal(str(value).replace("?", ""))
        raise NotSupportedError("cannot translate Z3 model value {}".format(value))
