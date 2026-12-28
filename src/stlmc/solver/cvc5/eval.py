from ...constraints.constraints import BoolVal, IntVal, RealVal
from ...exceptions import NotSupportedError
from ..common.eval import Evaluator


class CVC5Evaluator(Evaluator):
    def __init__(self, assignments=None, solver=None, converter=None):
        self._assignments = assignments or {}
        self._solver = solver
        self._converter = converter

    def get_assignments(self):
        return dict(self._assignments)

    def eval(self, const):
        if self._solver is None:
            raise NotSupportedError("CVC5 has no active model")
        term = self._converter.convert(const)
        return _assignment_value(term, self._solver.getValue(term))


def _assignment_value(term, value):
    sort = term.getSort()
    if sort.isBoolean():
        return BoolVal(str(value.getBooleanValue()))
    if sort.isInteger():
        return IntVal(str(value.getIntegerValue()))
    if sort.isReal():
        return RealVal(str(value.getRealValue()))
    raise NotSupportedError("cannot translate CVC5 model value {}".format(value))


class _CVC5IncrementalEvaluator(CVC5Evaluator):
    def __init__(self, converter, assignments=None):
        self._converter = converter
        self._assignments = assignments or {}

    @property
    def _solver(self):
        return self._converter.solver
