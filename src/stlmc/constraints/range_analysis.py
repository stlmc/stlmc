"""Identify declared range conditions that still need a flow check."""

from fractions import Fraction

from .constraints import And, Eq, Function, Geq, Gt, IntVal, Leq, Lt, Ode, RealVal
from .polynomial import polynomial_terms
from .range_conditions import make_range_conditions
from .substitution import substitution


def analyze_range_conditions(variable, domain, dynamics, invariant, constants):
    """Return the interior checks required by the polynomial and ODE encoders.

    The caller must enforce the whole domain at both endpoints separately.
    """
    conditions = tuple(
        condition for condition in make_range_conditions(variable, domain)
        if not _invariant_implies(condition, invariant, constants)
    )
    if not conditions:
        return ()

    polynomial = _state_polynomial(variable, dynamics, constants)
    if polynomial is None:
        return conditions
    if isinstance(dynamics, Ode):
        # A constant rate suffices. Native forall_t does not imply
        # monotonicity, so preserve every remaining bound otherwise.
        return () if polynomial.keys() <= {()} else conditions
    if isinstance(dynamics, Function) and _has_initial_identity(polynomial, variable):
        if all(term.count("time") <= 1 for term in polynomial):
            return ()
        # Either atomic comparison forces the same monotonicity split in
        # the polynomial translator (SCP §6.3.1). Since F(0) = x(0) and
        # both endpoints satisfy both bounds, one such check suffices.
        return conditions[:1]
    return conditions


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


def _invariant_implies(condition, invariant, constants):
    if isinstance(invariant, And):
        return any(
            _invariant_implies(condition, child, constants)
            for child in invariant.children
        )
    directions = {Gt: 1, Geq: 1, Lt: -1, Leq: -1, Eq: 0}
    if type(invariant) not in directions:
        return False

    variable = condition.left
    direction = directions[type(invariant)]
    if invariant.left == variable:
        value = invariant.right
    elif invariant.right == variable:
        value = invariant.left
        direction = -direction
    else:
        return False
    if direction not in (0, directions[type(condition)]):
        return False

    value = substitution(value, constants)
    if not isinstance(value, (RealVal, IntVal)):
        return False
    try:
        limit = Fraction(str(condition.right.value))
        bound = Fraction(str(value.value))
    except (ValueError, TypeError):
        return False
    if bound == limit:
        return isinstance(invariant, (Gt, Lt)) or isinstance(condition, (Geq, Leq))
    return (bound - limit) * directions[type(condition)] > 0
