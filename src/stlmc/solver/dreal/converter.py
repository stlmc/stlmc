from decimal import Decimal, InvalidOperation
from functools import lru_cache, singledispatch

from ...constraints.analysis import get_max_bound, get_vars
from ...constraints.constraints import (
    Add, And, Arccos, Arcsin, Arctan, Bool, BoolVal, Constraint, Cos, Div, Eq,
    Forall, Function, Geq, Gt, Implies, Integral, IntVal, Leq, Lt, Mul,
    Neg, Neq, Not, Or, Pow, Real, RealVal, Sin, Sqrt, Sub, Tan, Variable,
)
from ...constraints.logical_normalization import reduce_not
from ...constraints.normalization import reverse_inequality, substitution_zero2t
from ...constraints.translation import make_dynamics_consts, make_forall_consts
from ...exceptions import NotSupportedError
from ..common.converter import Converter


class DRealConverter(Converter):
    def convert(self, formula):
        return drealObj(formula)


@singledispatch
def drealObj(const: Constraint):
    raise NotSupportedError('Something wrong :: ' + str(const) + ":" + str(type(const)))


@lru_cache(maxsize=1024)
def _numeral(text: str) -> str:
    # dReal 3.16.12 can report UNSAT for (= x 20) AND (= x 20.0).
    # Decimal construction and formatting preserve every supplied digit,
    # whereas normalize() can round to the current decimal context.
    try:
        number = Decimal(text)
    except InvalidOperation:
        return text
    if not number.is_finite():
        return text
    if number.is_zero():
        return "0"

    # Avoid expanding a short exponent into an enormous fixed-point string.
    if abs(number.adjusted()) > 1000:
        mantissa, exponent = format(number, "e").split("e")
        return mantissa.rstrip("0").rstrip(".") + "e" + exponent
    result = format(number, "f")
    return result.rstrip("0").rstrip(".") if "." in result else result


@drealObj.register(RealVal)
@drealObj.register(IntVal)
def _(const):
    return _numeral(str(const.value))


@drealObj.register(BoolVal)
def _(const: BoolVal):
    if const.value == 'True':
        return 'true'
    elif const.value == 'False':
        return 'false'
    else:
        raise NotSupportedError("Z3 solver cannot translate this")


@drealObj.register(Variable)
def _(const: Variable):
    v_id = str(const.id)
    v_id = v_id.replace("{", "@")
    v_id = v_id.replace("}", "@")
    v_id = v_id.replace(",", "@")
    return v_id


@drealObj.register(Geq)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(>= ' + x + ' ' + y + ')'
    return result


@drealObj.register(Gt)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(> ' + x + ' ' + y + ')'
    return result


@drealObj.register(Leq)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(<= ' + x + ' ' + y + ')'
    return result


@drealObj.register(Lt)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(< ' + x + ' ' + y + ')'
    return result


@drealObj.register(Eq)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(= ' + x + ' ' + y + ')'
    return result


@drealObj.register(Neq)
def _(const):
    reduceNot = Not(Eq(const.left, const.right))
    return drealObj(reduceNot)


@drealObj.register(Add)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(+ ' + x + ' ' + y + ')'
    return result


@drealObj.register(Sub)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(- ' + x + ' ' + y + ')'
    return result


@drealObj.register(Pow)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(^ ' + x + ' ' + y + ')'
    return result


@drealObj.register(Mul)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(* ' + x + ' ' + y + ')'
    return result


@drealObj.register(Div)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(/ ' + x + ' ' + y + ')'
    return result


@drealObj.register(Neg)
def _(const):
    x = drealObj(const.child)
    result = '(- ' + str(0) + ' ' + x + ')'
    return result


@drealObj.register(Sqrt)
def _(const):
    x = drealObj(const.child)
    result = '(sqrt ' + x + ')'
    return result


@drealObj.register(Sin)
def _(const):
    x = drealObj(const.child)
    result = '(sin ' + x + ')'
    return result


@drealObj.register(Cos)
def _(const):
    x = drealObj(const.child)
    result = '(cos ' + x + ')'
    return result


@drealObj.register(Tan)
def _(const):
    x = drealObj(const.child)
    result = '(/ (sin ' + x + ') (cos ' + x + '))'
    return result


@drealObj.register(Arcsin)
def _(const):
    x = drealObj(const.child)
    result = '(asin ' + x + ')'
    return result


@drealObj.register(Arccos)
def _(const):
    x = drealObj(const.child)
    result = '(acos ' + x + ')'
    return result


@drealObj.register(Arctan)
def _(const):
    x = drealObj(const.child)
    result = '(atan ' + x + ')'
    return result


@drealObj.register(And)
def _(const):
    yicesargs = [drealObj(c) for c in const.children]
    if len(yicesargs) < 1:
        return 'true'
    elif len(yicesargs) < 2:
        return yicesargs[0]
    else:
        result = '(and ' + ' '.join(yicesargs) + ')'
        return result


@drealObj.register(Or)
def _(const):
    yicesargs = [drealObj(c) for c in const.children]
    if len(yicesargs) < 1:
        return 'false'
    elif len(yicesargs) < 2:
        return yicesargs[0]
    else:
        result = '(or ' + ' '.join(yicesargs) + ')'
        return result


@drealObj.register(Implies)
def _(const):
    x = drealObj(const.left)
    y = drealObj(const.right)
    result = '(=> ' + x + ' ' + y + ')'
    return result


@drealObj.register(Not)
def _(const):
    x = drealObj(const.child)
    result = '(not ' + x + ')'
    return result


@drealObj.register(Integral)
def _(const: Integral):
    if isinstance(const.dynamics, Function):
        return drealObj(make_dynamics_consts(const.dynamics))

    s = const.end_vector[0].id.find("_")
    e = const.end_vector[0].id.rfind("_")

    new_end_vector = const.end_vector.copy()
    new_start_vector = const.start_vector.copy()

    bound = const.end_vector[0].id[s + 1:e]

    new_end_vector.append(Real("g@clock_" + str(bound) + "_t"))
    new_start_vector.append(Real("g@clock_" + str(bound) + "_0"))

    setting_end = "(= " + str(new_end_vector).replace(",", "") + " (integral 0. "

    setting_end = setting_end + "time_" + bound + " " + str(new_start_vector).replace(",",
                                                                                      "") + " flow_" + str(
        int(const.current_mode_number) + 1) + "))"

    return setting_end


@drealObj.register(Forall)
def _(const: Forall):
    if isinstance(const.const, (Or, Implies)):
        from ...constraints.quantified_flow import eliminate_boolean_flow_condition
        return drealObj(eliminate_boolean_flow_condition(const))
    if isinstance(const.integral.dynamics, Function):
        bound_str = str(int(const.end_tau.id[4:]) - 1)
        if len(get_vars(const.const)) == 0 or isinstance(const.const, Bool):
            return drealObj(const.const)
        if isinstance(const.const, Not):
            if isinstance(const.const.child, Bool):
                return drealObj(const.const)
            reduced = reduce_not(const.const)
            return drealObj(Forall(
                const.current_mode_number, const.end_tau, const.start_tau,
                reduced, const.integral,
            ))
        if isinstance(const.const, Implies):
            left = Forall(
                const.current_mode_number, const.end_tau, const.start_tau,
                reduce_not(Not(const.const.left)), const.integral,
            )
            right = Forall(
                const.current_mode_number, const.end_tau, const.start_tau,
                const.const.right, const.integral,
            )
            return drealObj(Or([left, right]))
        if isinstance(const.const, (And, Or)):
            children = [
                child if isinstance(child, Bool) else Forall(
                    const.current_mode_number, const.end_tau,
                    const.start_tau, child, const.integral,
                )
                for child in const.const.children
            ]
            return drealObj(const.const.__class__(children))

        op_dict = {Gt: Gt, Geq: Geq, Lt: Lt, Leq: Leq, Eq: Eq, Neq: Neq}
        expression = Sub(const.const.left, const.const.right)
        normalized = reverse_inequality(
            op_dict[type(const.const)](expression, RealVal("0"))
        )
        algebraic = make_forall_consts(Forall(
            const.current_mode_number, const.end_tau, const.start_tau,
            normalized, const.integral,
        ))
        return drealObj(And([
            Eq(Real("currentMode_" + bound_str),
               RealVal(str(const.current_mode_number))),
            algebraic,
        ]))

    cur_inv = substitution_zero2t(const.const)
    # all bounds are same
    bound = get_max_bound(const.const)
    d_obj = drealObj(cur_inv)
    return "(and (= currentMode_{} {}) (forall_t {} [0 time_{}] ({})))".format(bound, const.current_mode_number,
                                                                               const.current_mode_number + 1, bound,
                                                                               d_obj)
