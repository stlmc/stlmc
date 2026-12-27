"""Bounded, solver-free identity checks for polynomial solution flows.

Nonzero constant initial offsets are errors: no initial state can satisfy them.
Other warnings are advisory: identities may hold on restricted initial states.
Unsupported or oversized expressions are skipped, not certified as valid.
"""
from fractions import Fraction
import warnings

from ..constraints.polynomial import add_terms, multiply_terms, polynomial_terms
from ..exceptions import NotSupportedError


class ClosedFormFlowWarning(UserWarning):
    """Initial-value or subdivision consistency of a solution flow is suspect."""


class InvalidSolutionFlowError(NotSupportedError):
    """A closed-form flow provably contradicts its initial value."""


def _substitute(polynomial, mapping):
    result = {}
    for term, coefficient in polynomial.items():
        product = {(): coefficient}
        for name in term:
            product = multiply_terms(product, mapping.get(name, {(name,): Fraction(1)}))
        result = add_terms(result, product)
    return result


def validate_solution_flow(variables, expressions, file_name, locations):
    """Check F(0,x)=x and vector restart identity without solving a model."""
    try:
        polynomials = {}
        for variable, expression in zip(variables, expressions):
            try:
                polynomials[variable.id] = polynomial_terms(expression)
            except (ValueError, ZeroDivisionError, OverflowError, RecursionError):
                continue
        failures = []
        definite = []
        for name, polynomial in polynomials.items():
            difference = add_terms(
                _substitute(polynomial, {'time': {}}), {(name,): Fraction(1)}, -1,
            )
            if difference:
                offset = str(difference[()]) if set(difference) == {()} else 'state-dependent'
                failures.append((name, offset))
                if set(difference) == {()}:
                    definite.append((name, offset))
        if failures:
            token = locations[(definite or failures)[0][0]]
            message = ('FLOW_INITIAL_VALUE: solution flow at t=0 is not '
                'identically its initial value: {}. Check admissible initial '
                'states and flow equations; verification may be misleading. '
                'The model has not been modified.').format(
                    ', '.join('{} (offset {})'.format(*item) for item in failures))
            if definite:
                message = ('{}:{}:{}: FLOW_INITIAL_VALUE: invalid solution '
                    'flow: nonzero constant initial offset for {}. F(0,x)=x '
                    'cannot hold for any initial state. Correct the flow '
                    'equations; verification was not started.').format(
                        file_name, token.line, token.column,
                        ', '.join('{} (offset {})'.format(*item) for item in definite))
        else:
            if len(polynomials) != len(variables):
                return
            symbols = {n for p in polynomials.values() for term in p for n in term}
            first, second = '__flow_check_s', '__flow_check_t'
            while first in symbols or second in symbols:
                first += '_'
                second += '_'
            s, t = {(first,): Fraction(1)}, {(second,): Fraction(1)}
            # Simultaneous state substitutions, including coupled flows.
            mapping = {name: _substitute(p, {'time': t})
                       for name, p in polynomials.items()}
            mapping['time'] = s
            failures = [
                name for name, p in polynomials.items()
                if add_terms(_substitute(p, mapping),
                             _substitute(p, {'time': add_terms(s, t)}), -1)
            ]
            if not failures:
                return
            token = locations[failures[0]]
            message = ('FLOW_SUBDIVISION: solution flow does not satisfy '
                'F(s+t,x)=F(s,F(t,x)) for arbitrary initial states: {}. '
                'Additional STL partition points may change the trajectory. '
                'Check initial-state restrictions or represent the required '
                'clock/state explicitly. The model has not been modified.').format(
                    ', '.join(failures))
    except (ValueError, ZeroDivisionError, OverflowError, RecursionError):
        return
    if definite:
        raise InvalidSolutionFlowError(message)
    # Keep warning emission outside the unsupported-expression handler; warning
    # filters configured as errors must propagate normally.
    warnings.warn_explicit(message, ClosedFormFlowWarning, file_name, token.line)
