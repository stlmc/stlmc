from contextlib import contextmanager
from functools import singledispatch

import z3

from ...constraints.constraints import (
    Add, And, Bool, BoolVal, Constraint, Div, Eq, Forall, Geq, Gt,
    Implies, IntVal, Integral, Leq, Lt, Mul, Neg, Neq, Not, Or, Pow,
    Real, RealVal, Sub, Variable,
)
from ...constraints.analysis import get_vars
from ...constraints.logical_normalization import reduce_not
from ...constraints.normalization import reverse_inequality
from ...constraints.translation import make_forall_consts, make_dynamics_consts
from ...exceptions import NotSupportedError
from ..common.converter import Converter


class Z3Converter(Converter):
    def __init__(self):
        self._atoms = None
        self._boolean_assignments = None

    @contextmanager
    def conversion_scope(self, clauses):
        """Reuse stable predicates and literal translations for one scenario search."""
        previous = self._atoms, self._boolean_assignments
        # Keep each source alive for the lifetime of its identity key. STLmc
        # expressions can overload equality and are mutable between searches.
        self._atoms = {
            id(atom): (atom, {}) for atom in clauses
            if isinstance(atom, (Eq, Neq, Geq, Gt, Leq, Lt))
        }
        self._boolean_assignments = {}
        try:
            yield
        finally:
            self._atoms, self._boolean_assignments = previous

    def convert(self, formula):
        if self._atoms is None:
            return z3Obj(formula)

        # Blocking clauses are rebuilt per candidate. Reuse their literals
        # without retaining the whole clause or dropping auxiliary assignments.
        if isinstance(formula, Not) and isinstance(formula.child, And):
            return z3.Not(_conjunction([self.convert(c) for c in formula.child.children]))

        # The minimizer wraps the same atom in a fresh Eq on every candidate.
        # Keep the two polarities separate, and never cache a model evaluation.
        atom, polarity = formula, None
        if (isinstance(formula, Eq) and isinstance(formula.right, BoolVal)
                and formula.right.value in ("True", "False")):
            atom, polarity = formula.left, formula.right.value
            if isinstance(atom, Bool):
                # Match the string symbol used by the Variable translator.
                key = (str(atom.id), polarity)
                if key not in self._boolean_assignments:
                    self._boolean_assignments[key] = z3Obj(formula)
                return self._boolean_assignments[key]

        entry = self._atoms.get(id(atom))
        if entry is None:
            return z3Obj(formula)

        source, terms = entry
        if None not in terms:
            terms[None] = z3Obj(source)
        if polarity not in terms:
            terms[polarity] = terms[None] == z3Obj(formula.right)
        return terms[polarity]


@singledispatch
def z3Obj(const: Constraint):
    raise NotSupportedError('Something wrong :: ' + str(const) + ":" + str(type(const)))


@z3Obj.register(RealVal)
def _(const: RealVal):
    if const.value == "inf":
        return z3.RealVal("99999")
    return z3.RealVal(const.value)


@z3Obj.register(IntVal)
def _(const: IntVal):
    if const.value == "inf":
        return z3.IntVal("99999")
    return z3.IntVal(const.value)


@z3Obj.register(BoolVal)
def _(const: BoolVal):
    if const.value == 'True':
        return z3.BoolVal(True)
    elif const.value == 'False':
        return z3.BoolVal(False)
    else:
        raise NotSupportedError("Z3 solver cannot translate this")


@z3Obj.register(Variable)
def _(const: Variable):
    op = {'bool': z3.Bool, 'real': z3.Real, 'int': z3.Int}
    return op[const.type](str(const.id))


@z3Obj.register(Geq)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x >= y


@z3Obj.register(Gt)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x > y


@z3Obj.register(Leq)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x <= y


@z3Obj.register(Lt)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x < y


@z3Obj.register(Eq)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x == y


@z3Obj.register(Neq)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x != y


@z3Obj.register(Add)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x + y


@z3Obj.register(Sub)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x - y


@z3Obj.register(Pow)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x ** y


@z3Obj.register(Mul)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x * y


@z3Obj.register(Div)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return x / y


@z3Obj.register(Neg)
def _(const):
    x = z3Obj(const.child)
    return -x


def _conjunction(terms):
    if not terms:
        return z3.BoolVal(True)
    if len(terms) == 1:
        return terms[0]
    return z3.And(terms)


@z3Obj.register(And)
def _(const):
    return _conjunction([z3Obj(c) for c in const.children])


@z3Obj.register(Or)
def _(const):
    z3args = [z3Obj(c) for c in const.children]
    if len(z3args) < 1:
        return z3.BoolVal(False)
    elif len(z3args) < 2:
        return z3args[0]
    else:
        return z3.Or(z3args)


@z3Obj.register(Implies)
def _(const):
    x = z3Obj(const.left)
    y = z3Obj(const.right)
    return z3.Implies(x, y)


@z3Obj.register(Not)
def _(const):
    x = z3Obj(const.child)
    return z3.Not(x)


@z3Obj.register(Integral)
def _(const: Integral):
    return z3Obj(make_dynamics_consts(const.dynamics))


@z3Obj.register(Forall)
def _(const: Forall):
    if isinstance(const.const, (Or, Implies)):
        from ...constraints.quantified_flow import flow_condition_at_time
        time = z3.FreshReal("stlmc_flow_time")
        body = z3Obj(flow_condition_at_time(const, Real(time.decl().name())))
        duration = z3Obj(Sub(const.end_tau, const.start_tau))
        bound = int(const.end_tau.id[4:]) - 1
        return z3.And(
            z3Obj(Eq(Real("currentMode_{}".format(bound)),
                     RealVal(str(const.current_mode_number)))),
            z3.ForAll([time], z3.Implies(
                z3.And(time > 0, time < duration), body)),
        )
    bound_str = str(int(const.end_tau.id[4:]) - 1)

    if len(get_vars(const.const)) == 0:
        return z3Obj(const.const)

    new_forall_const = const.const
    if isinstance(const.const, Bool):
        return z3Obj(const.const)
    if get_vars(const.const) is None:
        return z3Obj(const.const)
    if isinstance(const.const, Not):
        if isinstance(const.const.child, Bool):
            return "(not " + z3Obj(const.const.child) + ")"
        if isinstance(const.const.child, Not):
            return z3Obj(const.const.child.child)
        reduced_const = reduce_not(const.const)
        new_const = z3Obj(
            Forall(const.current_mode_number, const.end_tau, const.start_tau, reduced_const, const.integral))
        return new_const
    elif isinstance(const.const, Implies):
        left = reduce_not(Not(const.const.left))
        right = const.const.right
        left_new = z3Obj(Forall(const.current_mode_number, const.end_tau, const.start_tau, left, const.integral))
        right_new = z3Obj(Forall(const.current_mode_number, const.end_tau, const.start_tau, right, const.integral))
        return "(or " + z3Obj(left_new) + " " + z3Obj(right_new) + ")"
    elif isinstance(const.const, And) or isinstance(const.const, Or):
        result = list()
        for c in const.const.children:
            if isinstance(c, Bool):
                result.append(z3Obj(c))
            elif get_vars(c) is None:
                result.append(z3Obj(c))
            else:
                result.append(
                    z3Obj(Forall(const.current_mode_number, const.end_tau, const.start_tau, c, const.integral)))

        if isinstance(const.const, Or):
            return z3.Or(*result)
        else:
            return z3.And(*result)
    elif not isinstance(const.const, Bool):
        op_dict = {Gt: Gt, Geq: Geq, Lt: Lt, Leq: Leq, Eq: Eq, Neq: Neq}
        exp = Sub(const.const.left, const.const.right)
        new_forall_child_const = reverse_inequality(op_dict[const.const.__class__](exp, RealVal('0')))
        new_forall_const = make_forall_consts(
            Forall(const.current_mode_number, const.end_tau, const.start_tau, new_forall_child_const, const.integral))
    new_const = And([Eq(Real("currentMode_" + bound_str), RealVal(str(const.current_mode_number))),
                     new_forall_const])
    return z3Obj(new_const)
