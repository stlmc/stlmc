import abc

from ..constraints.constraints import (
    And, BinaryTemporalFormula, Formula, GloballyFormula,
    Interval, Leaf, Leq, Lt, NonLeaf, Not, Real, RealVal,
    UnaryTemporalFormula,
)
from ..constraints.logical_normalization import reduce_not
from ..constraints.robustness_transform import relaxing
from ..constraints.substitution import substitution
from ..encoding.time import make_zeno_time_const, make_non_zeno_time_const
from ..exceptions import NotSupportedError


class Goal(abc.ABC):
    def __init__(self, time_enc_func):
        self.time_encoding_function = time_enc_func
        self.partition_size = 0

    @abc.abstractmethod
    def get_formula(self):
        pass

    @abc.abstractmethod
    def clear(self):
        pass


class StlGoal(Goal):
    """Formula container encoded by the shared bounded-STL layer."""

    def __init__(self, formula: Formula, time_enc_func=None):
        super().__init__(time_enc_func or make_zeno_time_const)
        self.formula = formula

    def get_formula(self):
        return self.formula

    def clear(self):
        pass


class ReachGoal(Goal):
    def clear(self):
        pass

    # get core.formula. of some type...
    def __init__(self, formula: Formula, time_enc_func=None):
        if time_enc_func is None:
            super().__init__(make_zeno_time_const)
        else:
            super().__init__(time_enc_func)
        self.formula = formula
        assert isinstance(formula, Formula)
        # assert is_proposition(self.formula)

    def get_formula(self):
        return self.formula

    def observe(self, model, proposition_dict, threshold):
        target = substitution(self.formula, proposition_dict)
        validate_reach_formula(target)
        return model.with_reach_observer(relaxing(target, threshold))


def validate_reach_formula(formula: Formula):
    """Reject temporal reach targets; reachability is defined for states."""
    waiting = [formula]
    while waiting:
        current = waiting.pop()
        if isinstance(current, (UnaryTemporalFormula, BinaryTemporalFormula)):
            raise NotSupportedError(
                "reachability requires a state formula without temporal operators: {}"
                .format(formula)
            )
        if isinstance(current, NonLeaf):
            waiting.extend(current.children)


class GoalFactory:
    def __init__(self, raw_goal: Formula, is_zeno=True):
        self.raw_goal = raw_goal
        self.time_function = None
        if is_zeno:
            self.time_function = make_zeno_time_const
        else:
            self.time_function = make_non_zeno_time_const

    def generate_goal(self, is_reach=False):
        if is_reach:
            return ReachGoal(self.raw_goal, self.time_function)
        return StlGoal(self.raw_goal, self.time_function)


# for reach optimization
def optimize(formula: Formula) -> Formula:
    def _check_if_suitable(_formula: Formula):
        if _formula is None or not isinstance(_formula, GloballyFormula):
            return False
        count = 0
        waiting_queue = set()
        waiting_queue.add((count, _formula))
        while len(waiting_queue) > 0:
            count = count + 1
            _, t = waiting_queue.pop()
            if isinstance(t, Leaf):
                pass
            elif isinstance(t, NonLeaf):
                if (isinstance(t, UnaryTemporalFormula) or isinstance(t, BinaryTemporalFormula)) and count > 1:
                    return False
                for child in t.children:
                    waiting_queue.add((count, child))
            else:
                continue
        return True

    def _transform(_formula: GloballyFormula) -> Formula:
        # local : [0, inf] => ..
        # local : [a , b] => tau \in [a, b]
        _local = _formula.local_time
        assert isinstance(_local, Interval)
        _tau = Real("tau")
        _zero = RealVal("0.0")
        _inf = RealVal("inf")
        if _local.left.value == _zero.value and _local.right.value == _inf.value:
            return Not(_formula.child)

        _op_dict = {True: Leq, False: Lt}
        _left_const = _op_dict[_local.left_end](_local.left, _tau)
        _right_const = _op_dict[_local.right_end](_tau, _local.right)
        return And([_left_const, _right_const, Not(_formula.child)])

    formula = reduce_not(formula)
    if _check_if_suitable(formula):
        assert isinstance(formula, GloballyFormula)
        return _transform(formula)
    return formula


def reach_goal(goal: Goal) -> Goal:
    return ReachGoal(goal.get_formula(), goal.time_encoding_function)
