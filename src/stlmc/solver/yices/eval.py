from fractions import Fraction
from weakref import finalize

from yices import Terms

from ...constraints.constraints import Bool, BoolVal, Int, IntVal, Real, RealVal
from ...exceptions import NotSupportedError
from ..common.eval import Evaluator


class YicesEvaluator(Evaluator):
    def __init__(self, _yices_model):
        self._yices_model = _yices_model

    # solver_model_to_generalized_model
    def get_assignments(self):
        new_dict = dict()
        if self._yices_model is None:
            return new_dict
        for e in self._yices_model.collect_defined_terms():
            # The pretty-printer truncates long generated identifiers at its
            # default width. Query the symbol itself, never its display text.
            name = Terms.get_name(e)
            if name is None:
                raise NotSupportedError("Yices model contains an unnamed variable")
            if Terms.is_real(e):
                new_dict[Real(name)] = RealVal(str(self._yices_model.get_float_value(e)))
            elif Terms.is_int(e):
                new_dict[Int(name)] = IntVal(str(self._yices_model.get_integer_value(e)))
            elif Terms.is_bool(e):
                new_dict[Bool(name)] = BoolVal(str(self._yices_model.get_bool_value(e)))
            else:
                NotSupportedError("cannot generate assignments")
        return new_dict


class _YicesIncrementalEvaluator(Evaluator):
    def __init__(self, model, converter, variables):
        self._model = model
        self._release = finalize(self, model.dispose)
        self._converter = converter
        self._assignments = {v: self.eval(v) for v in variables}

    def get_assignments(self):
        return dict(self._assignments)

    def eval(self, formula):
        term = self._converter.convert(formula)
        if Terms.is_bool(term):
            return BoolVal(str(self._model.get_bool_value(term)))
        # Native value terms retain arbitrarily large exact rationals; the
        # Python get_fraction_value wrapper is limited to rational64.
        value = self._model.get_value_as_term(term)
        if value < 0:
            raise NotSupportedError("Yices cannot produce an exact model value")
        width = 80
        text = Terms.to_string(value, width=width, height=0)
        while "..." in text:
            if width >= (1 << 30):
                raise NotSupportedError("Yices exact model value exceeds printer limits")
            width *= 2
            text = Terms.to_string(value, width=width, height=0)
        if self._converter.integer_expression(formula):
            return IntVal(str(int(Fraction(text))))
        if Terms.is_real(term):
            return RealVal(str(Fraction(text)))
        raise NotSupportedError("unsupported Yices model value")
