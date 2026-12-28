from contextvars import ContextVar
from fractions import Fraction
from functools import singledispatch

from yices import Config, Context, Model, Status, Terms, Types

from ...constraints.constraints import (
    Add, And, Bool, BoolVal, Constraint, Div, Eq, Forall, Geq, Gt,
    Implies, Int, IntVal, Integral, Leq, Lt, Mul, Neg, Neq, Not, Or, Pow,
    Real, RealVal, Sub, Variable,
)
from ...constraints.analysis import get_vars
from ...constraints.logical_normalization import reduce_not
from ...constraints.normalization import reverse_inequality
from ...constraints.translation import make_forall_consts, make_dynamics_consts

from ...exceptions import NotSupportedError
from ..common.converter import Converter


_query_variables = ContextVar("yices_query_variables", default=None)


class YicesConverter(Converter):
    """Emit the text consumed by the final Yices query and SMT dump."""

    def convert(self, formula):
        return yicesObj(formula)


class _YicesIncrementalConverter(Converter):
    """Native terms avoid the process-global symbol table used by yicesObj."""

    def __init__(self):
        self.variables = {}

    @classmethod
    def integer_expression(cls, formula):
        # Yices canonicalizes integral Real constants to integer terms. Keep
        # the Formula sort when selecting division and translating model values.
        if isinstance(formula, (Int, IntVal)):
            return True
        if isinstance(formula, Neg):
            return cls.integer_expression(formula.child)
        if isinstance(formula, (Add, Sub, Mul, Div)):
            return (cls.integer_expression(formula.left)
                    and cls.integer_expression(formula.right))
        return False

    def convert(self, formula):
        if isinstance(formula, BoolVal):
            if formula.value not in ("True", "False"):
                raise NotSupportedError("invalid Boolean value")
            return Terms.true() if formula.value == "True" else Terms.false()
        if isinstance(formula, (RealVal, IntVal)):
            value = "99999" if formula.value == "inf" else formula.value
            fraction = Fraction(value)
            if isinstance(formula, IntVal) and fraction.denominator != 1:
                raise NotSupportedError("non-integral IntVal")
            return Terms.parse_rational(str(fraction))
        if isinstance(formula, Variable):
            if formula not in self.variables:
                sorts = {"bool": Types.bool_type, "real": Types.real_type,
                         "int": Types.int_type}
                self.variables[formula] = Terms.new_uninterpreted_term(sorts[formula.type]())
            return self.variables[formula]
        if isinstance(formula, (And, Or)):
            terms = [self.convert(c) for c in formula.children]
            if not terms:
                return Terms.true() if isinstance(formula, And) else Terms.false()
            return Terms.yand(terms) if isinstance(formula, And) else Terms.yor(terms)
        if isinstance(formula, (Not, Neg)):
            return (Terms.ynot if isinstance(formula, Not) else Terms.neg)(self.convert(formula.child))
        if isinstance(formula, Pow):
            try:
                exponent = Fraction(formula.right.value)
            except (AttributeError, ValueError, ZeroDivisionError) as error:
                raise NotSupportedError("Yices requires an integer exponent") from error
            if exponent.denominator != 1 or exponent < 0:
                raise NotSupportedError("Yices requires a non-negative integer exponent")
            return Terms.power(self.convert(formula.left), int(exponent))
        if isinstance(formula, Div):
            operation = Terms.idiv if self.integer_expression(formula) else Terms.division
            return operation(self.convert(formula.left), self.convert(formula.right))
        operations = {
            Eq: Terms.eq, Neq: lambda a, b: Terms.ynot(Terms.eq(a, b)),
            Geq: Terms.arith_geq_atom, Gt: Terms.arith_gt_atom,
            Leq: Terms.arith_leq_atom, Lt: Terms.arith_lt_atom,
            Add: Terms.add, Sub: Terms.sub, Mul: Terms.mul,
            Div: Terms.division, Implies: Terms.implies,
        }
        if type(formula) in operations:
            return operations[type(formula)](self.convert(formula.left), self.convert(formula.right))
        raise NotSupportedError("unsupported incremental Yices formula: {}".format(type(formula)))


@singledispatch
def yicesObj(const: Constraint):
    raise NotSupportedError('Something wrong :: ' + str(const) + ":" + str(type(const)))


@yicesObj.register(RealVal)
def _(const: RealVal):
    if const.value == "inf":
        return "99999"
    return str(const.value)


@yicesObj.register(IntVal)
def _(const: IntVal):
    if const.value == "inf":
        return "99999"
    return str(const.value)


@yicesObj.register(BoolVal)
def _(const: BoolVal):
    if const.value == 'True':
        return 'true'
    elif const.value == 'False':
        return 'false'
    else:
        raise NotSupportedError("Yices solver cannot translate this")


@yicesObj.register(Variable)
def _(const: Variable):
    variables = _query_variables.get()
    if variables is not None:
        variables.add(const)
    op = {'bool': Types.bool_type(), 'real': Types.real_type(), 'int': Types.int_type()}
    x = Terms.new_uninterpreted_term(op[const.type], str(const.id))

    return str(const.id)


@yicesObj.register(Geq)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(>= ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Gt)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(> ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Leq)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(<= ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Lt)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(< ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Eq)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(= ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Neq)
def _(const):
    reduceNot = Not(Eq(const.left, const.right))
    return yicesObj(reduceNot)


@yicesObj.register(Add)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(+ ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Sub)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(- ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Pow)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)

    cfg = Config()
    cfg.default_config_for_logic('QF_LRA')
    ctx = Context(cfg)
    red_val = Terms.new_uninterpreted_term(Types.real_type(), 'red')
    red = Terms.parse_term('(= red ' + y + ')')
    ctx.assert_formulas([red])
    status = ctx.check_context()

    if status == Status.SAT:
        model = Model.from_context(ctx, 1)
        yval = str(model.get_value(red_val))
    else:
        raise NotSupportedError("something wrong in divisor of power")
    cfg.dispose()
    ctx.dispose()
    result = '(^ ' + x + ' ' + yval + ')'
    return result


@yicesObj.register(Mul)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(* ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Div)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(/ ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Neg)
def _(const):
    x = yicesObj(const.child)
    result = '(- ' + str(0) + ' ' + x + ')'
    return result


@yicesObj.register(And)
def _(const):
    yicesargs = [yicesObj(c) for c in const.children]
    if len(yicesargs) < 1:
        return 'true'
    elif len(yicesargs) < 2:
        return yicesargs[0]
    else:
        result = '(and ' + ' '.join(yicesargs) + ')'
        return result


@yicesObj.register(Or)
def _(const):
    yicesargs = [yicesObj(c) for c in const.children]
    if len(yicesargs) < 1:
        return 'false'
    elif len(yicesargs) < 2:
        return yicesargs[0]
    else:
        result = '(or ' + ' '.join(yicesargs) + ')'
        return result


@yicesObj.register(Implies)
def _(const):
    x = yicesObj(const.left)
    y = yicesObj(const.right)
    result = '(=> ' + x + ' ' + y + ')'
    return result


@yicesObj.register(Not)
def _(const):
    x = yicesObj(const.child)
    result = '(not ' + x + ')'
    return result


@yicesObj.register(Integral)
def _(const: Integral):
    res = yicesObj(make_dynamics_consts(const.dynamics))

    return res


@yicesObj.register(Forall)
def _(const: Forall):
    if isinstance(const.const, (Or, Implies)):
        from ...constraints.quantified_flow import eliminate_boolean_flow_condition
        return yicesObj(eliminate_boolean_flow_condition(const))
    bound_str = str(int(const.end_tau.id[4:]) - 1)

    if len(get_vars(const.const)) == 0:
        return yicesObj(const.const)

    new_forall_const = const.const
    if isinstance(const.const, Bool):
        return yicesObj(const.const)
    if get_vars(const.const) is None:
        return yicesObj(const.const)
    if isinstance(const.const, Not):
        if isinstance(const.const.child, Bool):
            return "(not " + yicesObj(const.const.child) + ")"
        if isinstance(const.const.child, Not):
            return yicesObj(const.const.child.child)
        reduced_const = reduce_not(const.const)
        new_const = yicesObj(
            Forall(const.current_mode_number, const.end_tau, const.start_tau, reduced_const, const.integral))
        return new_const
    elif isinstance(const.const, Implies):
        left = reduce_not(Not(const.const.left))
        right = const.const.right
        left_new = yicesObj(Forall(const.current_mode_number, const.end_tau, const.start_tau, left, const.integral))
        right_new = yicesObj(Forall(const.current_mode_number, const.end_tau, const.start_tau, right, const.integral))
        return "(or " + yicesObj(left_new) + " " + yicesObj(right_new) + ")"
    elif isinstance(const.const, And) or isinstance(const.const, Or):
        result = list()
        for c in const.const.children:
            if isinstance(c, Bool):
                result.append(yicesObj(c))
            elif get_vars(c) is None:
                result.append(yicesObj(c))
            else:
                result.append(
                    yicesObj(Forall(const.current_mode_number, const.end_tau, const.start_tau, c, const.integral)))

        if isinstance(const.const, Or):
            return '(or ' + ' '.join(result) + ')'
        else:
            return '(and ' + ' '.join(result) + ')'
    elif not isinstance(const.const, Bool):
        op_dict = {Gt: Gt, Geq: Geq, Lt: Lt, Leq: Leq, Eq: Eq, Neq: Neq}
        exp = Sub(const.const.left, const.const.right)
        new_forall_child_const = reverse_inequality(op_dict[const.const.__class__](exp, RealVal('0')))
        new_forall_const = make_forall_consts(
            Forall(const.current_mode_number, const.end_tau, const.start_tau, new_forall_child_const, const.integral))
    new_const = And([Eq(Real("currentMode_" + bound_str), RealVal(str(const.current_mode_number))),
                     new_forall_const])
    return yicesObj(new_const)
