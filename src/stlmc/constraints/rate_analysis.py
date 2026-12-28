"""Extract exact numeric rates from individual ODEs."""

from dataclasses import dataclass

from .constraints import Add, Div, Expr, IntVal, Mul, Neg, Ode, RealVal, Sub, Variable
from .substitution import substitution
from ..exceptions import NotSupportedError


@dataclass(frozen=True)
class RateAnalysis:
    """Rates common to all modes and residual rates keyed by module index."""

    common: dict[Variable, Expr]
    per_mode: dict[int, dict[Variable, Expr]]


def _is_rational_arithmetic(expression):
    if isinstance(expression, (IntVal, RealVal)):
        return True
    if isinstance(expression, Neg):
        return _is_rational_arithmetic(expression.child)
    if isinstance(expression, (Add, Sub, Mul, Div)):
        return (_is_rational_arithmetic(expression.left)
                and _is_rational_arithmetic(expression.right))
    return False


def _ode_rates(dynamics, constants, context):
    from sympy import Rational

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
    return rates


def _representable_rates(rates, context):
    representable = {}
    for variable, rate in rates.items():
        try:
            representable[variable] = context.from_sympy(rate)
        except (ValueError, OverflowError):
            continue
    return representable


def analyze_constant_rates(modules, constants) -> RateAnalysis:
    """Find exact numeric ODE rates and factor out the ones shared by all modes."""
    from .sympy_expression import SympyExpression

    context = SympyExpression()
    rates_by_mode = [_ode_rates(module.get("flow"), constants, context)
                     for module in modules]
    common = rates_by_mode[0].copy() if rates_by_mode else {}
    for rates in rates_by_mode[1:]:
        common = {variable: rate for variable, rate in common.items()
                  if rates.get(variable) == rate}
        if not common:
            break

    per_mode = {}
    for index, rates in enumerate(rates_by_mode):
        residual = _representable_rates(
            {variable: rate for variable, rate in rates.items() if variable not in common},
            context,
        )
        if residual:
            per_mode[index] = residual
    return RateAnalysis(_representable_rates(common, context), per_mode)
