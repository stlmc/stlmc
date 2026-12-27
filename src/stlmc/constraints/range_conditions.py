"""Build comparisons for the finite sides of a declared state range."""

from math import isfinite

from .constraints import Geq, Gt, Leq, Lt, RealVal


def make_range_conditions(variable, domain, *, is_range=False):
    left_closed, lower, upper, right_closed = domain
    bounds = (
        (lower, Geq if left_closed else Gt),
        (upper, Leq if right_closed else Lt),
    )
    return tuple(
        operator(variable, RealVal(bound), is_range=is_range)
        for bound, operator in bounds if isfinite(bound)
    )
