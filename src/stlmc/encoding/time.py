import math

from ..constraints.constraints import (
    Add, And, Div, Eq, Geq, IntVal, Leq, Lt, Mul, Neg, Ode, Real, RealVal, Sub,
)
from ..constraints.substitution import substitution
from ..exceptions import NotSupportedError


def segment_duration_bounds(bound, time_horizon):
    """Bound continuous segments, including STL variable-point splits.

    A bound of zero still contains one segment. Zero-length segments remain
    permitted here; STL/reach ordering supplies its existing strictness rules.
    """
    horizon = float(time_horizon)
    if not math.isfinite(horizon) or horizon < 0:
        raise ValueError("time-horizon must be finite and non-negative")
    if not isinstance(bound, int) or bound < 0:
        raise ValueError("bound must be a non-negative integer")
    children = []
    for index in range(bound + 1):
        duration = Sub(Real("tau_{}".format(index + 1)),
                       Real("tau_{}".format(index)))
        children.extend([
            Geq(duration, RealVal("0")),
            Leq(duration, RealVal(str(horizon))),
        ])
    return And(children)


def _is_rational_arithmetic(expression):
    if isinstance(expression, (IntVal, RealVal)):
        return True
    if isinstance(expression, Neg):
        return _is_rational_arithmetic(expression.child)
    if isinstance(expression, (Add, Sub, Mul, Div)):
        return (_is_rational_arithmetic(expression.left)
                and _is_rational_arithmetic(expression.right))
    return False


def uniform_constant_rates(modules, constants):
    """Return exact rates for variables with the same constant ODE in every mode."""
    from sympy import Rational
    from ..constraints.sympy_expression import SympyExpression

    context = SympyExpression()
    common = None
    for module in modules:
        dynamics = module.get("flow")
        if not isinstance(dynamics, Ode):
            return {}
        size = len(dynamics.vars)
        if len(dynamics.exps) != size or len(set(dynamics.vars)) != size:
            return {}
        rates = {}
        for variable, expression in zip(dynamics.vars, dynamics.exps):
            expression = substitution(expression, constants)
            if not _is_rational_arithmetic(expression):
                continue
            try:
                rate = context.to_sympy(expression)
            except NotSupportedError:
                continue
            if isinstance(rate, Rational):
                rates[variable] = rate
        if common is None:
            common = rates
        else:
            common = {variable: rate for variable, rate in common.items()
                      if rates.get(variable) == rate}
        if not common:
            return {}
    representable = {}
    for variable, rate in (common or {}).items():
        try:
            representable[variable] = context.from_sympy(rate)
        except (ValueError, OverflowError):
            continue
    return representable


def constant_rate_segment_equalities(rates, bound):
    """Give necessary endpoint equalities for one continuous segment."""
    duration = Sub(Real("tau_{}".format(bound + 1)), Real("tau_{}".format(bound)))
    return And([
        Eq(Real("{}_{}_t".format(variable.id, bound)),
           Add(Real("{}_{}_0".format(variable.id, bound)), Mul(rate, duration)))
        for variable, rate in rates.items()
    ])


def make_time_const(bound, time_bound, flag):
    time_const_children = list()
    op_dict = {True: Leq, False: Lt}

    ZenoOperator = op_dict[flag]

    # first constraint
    child_0 = ZenoOperator(RealVal('0'), Real('tau_1'))
    time_const_children.append(child_0)

    for k in range(1, bound):
        time_const_children.append(ZenoOperator(Real('tau_{}'.format(k)), Real('tau_{}'.format(k + 1))))

    child_last = Lt(Real('tau_{}'.format(bound)), RealVal(str(time_bound)))
    time_const_children.append(child_last)

    global_time_limitation = Eq(Real('tau_{}'.format(bound + 1)), RealVal(str(time_bound)))
    time_const_children.append(global_time_limitation)

    return time_const_children


def make_zeno_time_const(bound, time_bound):
    return make_time_const(bound, time_bound, True)


def make_non_zeno_time_const(bound, time_bound):
    return make_time_const(bound, time_bound, False)
