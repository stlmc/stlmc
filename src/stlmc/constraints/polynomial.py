"""Bounded structural expansion of arithmetic into rational polynomials."""
from fractions import Fraction

from .constraints import Add, Constant, Div, Mul, Neg, Pow, Sub, Variable


def add_terms(left, right, sign=1):
    result = dict(left)
    for term, coefficient in right.items():
        result[term] = result.get(term, Fraction(0)) + sign * coefficient
        if not result[term]:
            del result[term]
    if len(result) > 256:
        raise ValueError('polynomial size limit')
    return result


def multiply_terms(left, right):
    if len(left) * len(right) > 4096:
        raise ValueError('polynomial size limit')
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            if len(a) + len(b) > 64:
                raise ValueError('polynomial degree limit')
            term = tuple(sorted(a + b))
            result[term] = result.get(term, Fraction(0)) + x * y
    result = {term: value for term, value in result.items() if value}
    if len(result) > 256:
        raise ValueError('polynomial size limit')
    return result


def polynomial_terms(expression):
    """Expand into a bounded map from monomials to rational coefficients."""
    if isinstance(expression, Constant):
        number = Fraction(expression.value)
        return {(): number} if number else {}
    if isinstance(expression, Variable):
        return {(expression.id,): Fraction(1)}
    if isinstance(expression, Neg):
        return add_terms({}, polynomial_terms(expression.child), -1)
    if isinstance(expression, (Add, Sub)):
        return add_terms(
            polynomial_terms(expression.left), polynomial_terms(expression.right),
            -1 if isinstance(expression, Sub) else 1,
        )
    if isinstance(expression, Mul):
        return multiply_terms(polynomial_terms(expression.left), polynomial_terms(expression.right))
    if isinstance(expression, Div):
        denominator = polynomial_terms(expression.right)
        if set(denominator) != {()}:
            raise ValueError('nonconstant or zero denominator')
        return {term: value / denominator[()]
                for term, value in polynomial_terms(expression.left).items()}
    if isinstance(expression, Pow):
        exponent = polynomial_terms(expression.right)
        if set(exponent).difference({()}):
            raise ValueError('nonconstant exponent')
        number = exponent.get((), Fraction(0))
        if number.denominator != 1 or not 0 <= number <= 8:
            raise ValueError('unsupported exponent')
        result, base = {(): Fraction(1)}, polynomial_terms(expression.left)
        for _ in range(int(number)):
            result = multiply_terms(result, base)
        return result
    raise ValueError('unsupported expression')
