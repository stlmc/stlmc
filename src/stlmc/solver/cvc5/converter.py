from fractions import Fraction

import cvc5
from cvc5 import Kind

from ...constraints.constraints import (
    Add, And, Bool, BoolVal, Div, Eq, Forall, Geq, Gt, Implies, IntVal,
    Integral, Leq, Lt, Mul, Neg, Neq, Not, Or, Pow, Real, RealVal, Sub,
    Variable,
)
from ...constraints.analysis import get_vars
from ...constraints.logical_normalization import reduce_not
from ...constraints.normalization import reverse_inequality
from ...constraints.translation import make_dynamics_consts, make_forall_consts

from ...exceptions import NotSupportedError
from ..common.converter import Converter


class CVC5Converter(Converter):
    """Translate STLmc constraints without exposing CVC5 terms upstream."""

    def __init__(self, solver):
        self.solver = solver
        self.variables = {}

    def variable(self, variable):
        if variable not in self.variables:
            sorts = {
                "bool": self.solver.getBooleanSort(),
                "int": self.solver.getIntegerSort(),
                "real": self.solver.getRealSort(),
            }
            self.variables[variable] = self.solver.mkConst(
                sorts[variable.type], variable.id
            )
        return self.variables[variable]

    def convert(self, const):
        if isinstance(const, BoolVal):
            if const.value not in {"True", "False"}:
                raise NotSupportedError("CVC5 cannot translate {}".format(const))
            return self.solver.mkBoolean(const.value == "True")
        if isinstance(const, RealVal):
            return self.solver.mkReal("99999" if const.value == "inf" else const.value)
        if isinstance(const, IntVal):
            return self.solver.mkInteger("99999" if const.value == "inf" else const.value)
        if isinstance(const, Variable):
            return self.variable(const)
        if isinstance(const, Integral):
            return self.convert(make_dynamics_consts(const.dynamics))
        if isinstance(const, Forall):
            return self._forall(const)
        if isinstance(const, Pow):
            try:
                exponent = int(const.right.value)
            except (AttributeError, TypeError, ValueError) as error:
                raise NotSupportedError(
                    "CVC5 requires a non-negative integer exponent"
                ) from error
            if exponent < 0:
                raise NotSupportedError(
                    "CVC5 requires a non-negative integer exponent"
                )
            base = self.convert(const.left)
            if exponent == 0:
                return self.solver.mkReal(1)
            if exponent == 1:
                return base
            return self.solver.mkTerm(Kind.MULT, *([base] * exponent))
        unary = {Neg: Kind.NEG, Not: Kind.NOT}
        binary = {
            Geq: Kind.GEQ, Gt: Kind.GT, Leq: Kind.LEQ, Lt: Kind.LT,
            Eq: Kind.EQUAL, Neq: Kind.DISTINCT, Add: Kind.ADD,
            Sub: Kind.SUB, Mul: Kind.MULT, Div: Kind.DIVISION,
            Implies: Kind.IMPLIES,
        }
        multinary = {And: Kind.AND, Or: Kind.OR}
        if type(const) in unary:
            return self.solver.mkTerm(unary[type(const)], self.convert(const.child))
        if type(const) in binary:
            left = self.convert(const.left)
            right = self.convert(const.right)
            left_sort = left.getSort()
            right_sort = right.getSort()
            # SMT-LIB arithmetic permits Int terms in a Real context, but
            # the CVC5 API requires the coercion to be explicit.
            if left_sort.isInteger() and right_sort.isReal():
                left = self.solver.mkTerm(Kind.TO_REAL, left)
            elif left_sort.isReal() and right_sort.isInteger():
                right = self.solver.mkTerm(Kind.TO_REAL, right)
            return self.solver.mkTerm(
                binary[type(const)], left, right
            )
        if type(const) in multinary:
            children = [self.convert(child) for child in const.children]
            if not children:
                return self.solver.mkBoolean(type(const) is And)
            if len(children) == 1:
                return children[0]
            return self.solver.mkTerm(multinary[type(const)], *children)
        raise NotSupportedError(
            "CVC5 cannot translate {}: {}".format(const, type(const))
        )

    def _forall(self, const):
        if isinstance(const.const, (Or, Implies)):
            from ...constraints.quantified_flow import flow_condition_at_time
            time = self.solver.mkVar(self.solver.getRealSort(), "stlmc_flow_time")
            # Translate the local time as a bound variable, never a free
            # model constant. Restore the surrounding converter's bindings.
            elapsed = Real("__stlmc_bound_flow_time")
            previous = self.variables.get(elapsed)
            self.variables[elapsed] = time
            try:
                body = self.convert(flow_condition_at_time(const, elapsed))
            finally:
                if previous is None:
                    del self.variables[elapsed]
                else:
                    self.variables[elapsed] = previous
            duration = self.convert(Sub(const.end_tau, const.start_tau))
            guard = self.solver.mkTerm(Kind.AND,
                self.solver.mkTerm(Kind.GT, time, self.solver.mkReal(0)),
                self.solver.mkTerm(Kind.LT, time, duration))
            quantified = self.solver.mkTerm(Kind.FORALL,
                self.solver.mkTerm(Kind.VARIABLE_LIST, time),
                self.solver.mkTerm(Kind.IMPLIES, guard, body))
            bound = int(const.end_tau.id[4:]) - 1
            return self.solver.mkTerm(Kind.AND, self.convert(Eq(
                Real("currentMode_{}".format(bound)),
                RealVal(str(const.current_mode_number)))), quantified)
        bound = str(int(const.end_tau.id[4:]) - 1)
        if not get_vars(const.const) or isinstance(const.const, Bool):
            return self.convert(const.const)
        if isinstance(const.const, Not):
            return self.convert(Forall(
                const.current_mode_number, const.end_tau, const.start_tau,
                reduce_not(const.const), const.integral,
            ))
        if isinstance(const.const, Implies):
            rewritten = Or([Not(const.const.left), const.const.right])
            return self.convert(Forall(
                const.current_mode_number, const.end_tau, const.start_tau,
                rewritten, const.integral,
            ))
        if isinstance(const.const, (And, Or)):
            children = [
                self.convert(child) if isinstance(child, Bool) or not get_vars(child)
                else self.convert(Forall(
                    const.current_mode_number, const.end_tau, const.start_tau,
                    child, const.integral,
                ))
                for child in const.const.children
            ]
            kind = Kind.OR if isinstance(const.const, Or) else Kind.AND
            return children[0] if len(children) == 1 else self.solver.mkTerm(
                kind, *children
            )
        operators = {Gt: Gt, Geq: Geq, Lt: Lt, Leq: Leq, Eq: Eq, Neq: Neq}
        operator = operators.get(type(const.const))
        if operator is None:
            raise NotSupportedError("unsupported forall expression {}".format(const.const))
        expression = Sub(const.const.left, const.const.right)
        invariant = reverse_inequality(operator(expression, RealVal("0")))
        expanded = make_forall_consts(Forall(
            const.current_mode_number, const.end_tau, const.start_tau,
            invariant, const.integral,
        ))
        return self.convert(And([
            Eq(Real("currentMode_" + bound), RealVal(str(const.current_mode_number))),
            expanded,
        ]))


def cvc5Obj(const, solver=None):
    """Translate an STLmc constraint into a CVC5 term for adapter-level use."""
    active_solver = solver or cvc5.Solver()
    return CVC5Converter(active_solver).convert(const)


class _CVC5IncrementalConverter(CVC5Converter):
    """Exact internal arithmetic without changing the final solver adapter."""

    def __init__(self, state):
        self._native_state = state
        self.variables = state.variables

    @property
    def solver(self):
        return self._native_state.solver

    def convert(self, formula):
        if isinstance(formula, (RealVal, IntVal)):
            value = "99999" if formula.value == "inf" else formula.value
            fraction = Fraction(value)
            if isinstance(formula, RealVal):
                return self.solver.mkReal(str(fraction))
            if fraction.denominator != 1:
                raise NotSupportedError("non-integral IntVal")
            return self.solver.mkInteger(str(fraction.numerator))
        if isinstance(formula, Div):
            left, right = self.convert(formula.left), self.convert(formula.right)
            if left.getSort().isInteger() and right.getSort().isInteger():
                return self.solver.mkTerm(Kind.INTS_DIVISION, left, right)
        return super().convert(formula)
