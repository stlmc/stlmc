"""Identify declared range conditions that still need a flow check."""

from fractions import Fraction

from .constraints import And, Eq, Function, Geq, Gt, IntVal, Leq, Lt, Neg, Ode, Real, RealVal
from .polynomial import polynomial_terms
from .range_conditions import make_range_conditions
from .substitution import substitution


_BOUND_DIRECTIONS = {Gt: 1, Geq: 1, Lt: -1, Leq: -1, Eq: 0}


def analyze_range_conditions(variable, domain, dynamics, invariant, constants):
    """Return the interior checks required by the polynomial and ODE encoders.

    The caller must enforce the whole domain at both endpoints separately.
    """
    bounds = tuple(_invariant_bounds(variable, invariant, constants))
    conditions = tuple(
        condition for condition in make_range_conditions(variable, domain)
        if not any(_bound_implies(condition, bound) for bound in bounds)
    )
    if not conditions:
        return ()

    polynomial = _state_polynomial(variable, dynamics, constants)
    if polynomial is None:
        return conditions
    if isinstance(dynamics, Ode):
        return () if _rate_is_constant(polynomial, dynamics, constants) else conditions
    if isinstance(dynamics, Function) and _has_initial_identity(polynomial, variable):
        # Even a weaker scalar invariant already enforces the same
        # derivative-sign split for x(t) as a range comparison.
        if bounds or _function_is_monotone(polynomial):
            return ()
        # Either atomic comparison forces the same monotonicity split in
        # the polynomial translator (SCP §6.3.1). Since F(0) = x(0) and
        # both endpoints satisfy both bounds, one such check suffices.
        return conditions[:1]
    return conditions


def _function_is_monotone(polynomial):
    if all(term.count("time") <= 1 for term in polynomial):
        return True

    # A time-only derivative with coefficients of one sign keeps that
    # sign for any nonnegative segment duration.
    time_terms = {term: value for term, value in polynomial.items() if "time" in term}
    return (
        all(all(symbol == "time" for symbol in term) for term in time_terms)
        and len({value > 0 for value in time_terms.values()}) <= 1
    )


def _rate_is_constant(polynomial, dynamics, constants):
    dependencies = {symbol for term in polynomial for symbol in term}
    # A dependency is constant over the segment only when its ODE
    # polynomial is identically zero. Missing or ambiguous rates fail.
    return all(
        _state_polynomial(Real(symbol), dynamics, constants) == {}
        for symbol in dependencies
    )


def _has_initial_identity(polynomial, variable):
    at_zero = {
        term: coefficient for term, coefficient in polynomial.items()
        if "time" not in term
    }
    return at_zero == {(variable.id,): Fraction(1)}


def _state_polynomial(variable, dynamics, constants):
    expressions = [
        expression for state, expression in zip(dynamics.vars, dynamics.exps)
        if state == variable
    ]
    if len(expressions) != 1:
        return None
    try:
        return polynomial_terms(substitution(expressions[0], constants))
    except (ValueError, TypeError, ZeroDivisionError, OverflowError, RecursionError):
        return None


def _invariant_bounds(variable, invariant, constants):
    if isinstance(invariant, And):
        for child in invariant.children:
            yield from _invariant_bounds(variable, child, constants)
        return
    direction = _BOUND_DIRECTIONS.get(type(invariant))
    if direction is None:
        return

    # Keep the variable on the left. A compound Expr.__eq__ builds a
    # symbolic equality instead of returning a Python boolean.
    if variable == invariant.left:
        value = invariant.right
    elif variable == invariant.right:
        value = invariant.left
        direction = -direction
    else:
        return

    value = substitution(value, constants)
    sign = 1
    while isinstance(value, Neg):
        sign = -sign
        value = value.child
    if isinstance(value, (RealVal, IntVal)):
        try:
            bound = sign * Fraction(str(value.value))
        except (ValueError, TypeError, ZeroDivisionError):
            return
        yield direction, bound, isinstance(invariant, (Gt, Lt))


def _bound_implies(condition, invariant_bound):
    direction, bound, strict = invariant_bound
    wanted = _BOUND_DIRECTIONS[type(condition)]
    if direction not in (0, wanted):
        return False

    limit = Fraction(str(condition.right.value))
    if bound == limit:
        return strict or isinstance(condition, (Geq, Leq))
    return (bound - limit) * wanted > 0
