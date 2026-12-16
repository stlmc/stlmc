from functools import singledispatch
import time
from typing import Dict, Set

from .shared_stl import bounded_stl_formula
from ..encoding.batching import candidate_batch_formula
from ..encoding.path import PathProvider, SymbolicPathProvider
from ..encoding.static_learning import StaticLearner
from ..encoding.symbolic_discrete import reach_time_ordering
from ..encoding.time import segment_duration_bounds
from ..constraints.constraints import (
    And, BinaryFormula, Bool, Constraint, Eq, Forall, Formula, Geq, Gt,
    Implies, Integral, Leq, Lt, MultinaryFormula, Neq, NonLeaf, Not, Or,
    UnaryFormula,
)
from ..constraints.boolean_abstraction import make_boolean_abstract_consts
from ..constraints.analysis import size_of_tree
from ..constraints.substitution import substitution
from ..execution.runner import Algorithm
from ..objects.configuration import Configuration
from ..objects.goal import Goal, ReachGoal
from ..objects.model import Model
from ..solver.abstract_solver import JobSolver, SolverStatus
from ..utils.print import Printer
from ..utils.interrupt import raise_if_interrupted
from ..application.result import AlgorithmResult, SearchStatus
from ..application.options import RunOptions


# Compatibility name formerly imported from the two-step implementation.
fully_stable_stl_formula = bounded_stl_formula


class OneStepAlgorithm(Algorithm):
    """Solve the complete encoding directly, without two-step abstraction."""
    def __init__(self, path_provider: PathProvider = None,
                 formula_solver_factory=None, options=None):
        self.debug_name = ""
        self.path_provider = path_provider or SymbolicPathProvider()
        if formula_solver_factory is None:
            raise ValueError("formula_solver_factory is required")
        self.formula_solver_factory = formula_solver_factory
        self.options = options

    def set_debug(self, msg: str):
        self.debug_name = msg

    def run(self, model: Model, goal: Goal, goal_prop_dict: Dict, config: Configuration,
            solver: JobSolver, printer: Printer):
        options = self.options or RunOptions.from_configuration(config)
        bound = options.bound
        time_bound = options.time_bound
        solver_batch_size = options.solver_batch_size

        total_time = 0.0
        total_size = 0
        had_unknown = False
        finished_bound = bound
        delta = options.threshold

        goal_f = substitution(goal.get_formula(), goal_prop_dict)

        is_reach = isinstance(goal, ReachGoal)
        if is_reach:
            model = goal.observe(model, goal_prop_dict, delta)
            model.gen_reach_condition()
        else:
            model.gen_stl_condition()

        static_learner = StaticLearner(
            model, goal_f, self.formula_solver_factory
        )
        static_learner.generate_learned_clause(bound, delta)

        # The bound covers declared jumps and identity continuations.
        # A reach witness ends at the state after those transitions.
        for b in range(0, int(bound) + 1):
            raise_if_interrupted()
            bound_started = time.monotonic()

            model_const = model.make_consts(b)
            goal_started = time.monotonic()
            if is_reach:
                time_order_const = reach_time_ordering(
                    2 * b + 2, float(time_bound), terminal_jump=model.declared_jump_to(b),
                )
                stl_const = And([model.reached_at(b), time_order_const,
                                 segment_duration_bounds(b, options.time_horizon)])
            else:
                stl_const = bounded_stl_formula(
                    model, goal, goal_prop_dict, b, delta, float(time_bound),
                    options.use_unary_bounded_temporal_form,
                    time_horizon=options.time_horizon,
                )

            boolean_abstract = dict()
            boolean_abstract.update(model.boolean_abstract)
            boolean_abstract_consts = make_boolean_abstract_consts(boolean_abstract)
            goal_time = time.monotonic() - goal_started

            clause_in_consts = clause(And([model_const, stl_const, boolean_abstract_consts]))
            contradiction_const = static_learner.get_contradiction_upto(b, clause_in_consts)

            if model.is_gen_reach_condition():
                total_consts = And([model_const, contradiction_const, stl_const])
                total_size = size_of_tree(total_consts)
                reduction_dict = dict()
                for mac in boolean_abstract_consts.children:
                    assert isinstance(mac, Eq)
                    reduction_dict[mac.left] = mac.right
                total_consts = substitution(total_consts, reduction_dict)
            else:
                total_consts = And([model_const, contradiction_const, stl_const, boolean_abstract_consts])
                total_size = size_of_tree(total_consts)

            path_candidates = self.path_provider.candidates(model, b)
            bound_result = "True"
            found_assignment = None
            for offset in range(0, len(path_candidates), solver_batch_size):
                batch = path_candidates[offset:offset + solver_batch_size]
                batch_formula = candidate_batch_formula([
                    (total_consts, candidate.constraint) for candidate in batch
                ])
                query_name = "{}_b{:03d}_p{}-{}".format(
                    self.debug_name, b, batch[0].index, batch[-1].index
                )
                solve_result = solver.solve(
                    batch_formula, query_name=query_name
                )
                total_time += solve_result.elapsed
                if solve_result.status is SolverStatus.SAT:
                    bound_result = "False"
                    found_assignment = solve_result.assignment
                    break
                if solve_result.status is SolverStatus.UNKNOWN:
                    had_unknown = True
                    bound_result = "Unknown"

            total_time += goal_time
            solver_result = {
                "False": getattr(found_assignment, "sat_kind", "sat"),
                "True": "unsat",
                "Unknown": "unknown",
            }.get(bound_result, "unknown")
            printer.bound_finished(
                b, solver_result, time.monotonic() - bound_started,
                constraint_size=total_size,
            )

            finished_bound = b
            if bound_result == "False":
                is_candidate = solver_result == "delta-sat"
                legacy_status = "True" if is_reach else "False"
                return AlgorithmResult(
                    SearchStatus.CANDIDATE_FOUND if is_candidate else SearchStatus.WITNESS_FOUND,
                    total_time, finished_bound, found_assignment.get_assignments(),
                    legacy_status="Unknown" if is_candidate else legacy_status,
                    delta=getattr(found_assignment, "delta", None),
                )

            if len(path_candidates) == 0:
                break

            model.clear()
            goal.clear()
        # for reach case, we should translate the result in the opposite way
        if is_reach:
            if had_unknown:
                return AlgorithmResult(
                    SearchStatus.UNKNOWN, total_time, finished_bound,
                    legacy_status="Unknown",
                )
            return AlgorithmResult(
                SearchStatus.EXHAUSTED, total_time, finished_bound,
                legacy_status="False",
            )
        if had_unknown:
            return AlgorithmResult(
                SearchStatus.UNKNOWN, total_time, finished_bound,
                legacy_status="Unknown",
            )
        return AlgorithmResult(
            SearchStatus.EXHAUSTED, total_time, finished_bound,
            legacy_status="True",
        )

@singledispatch
def clause(const: Constraint):
    return set()


@clause.register(Lt)
def _(const: Lt):
    return {const}


@clause.register(Leq)
def _(const: Leq):
    return {const}


@clause.register(Gt)
def _(const: Gt):
    return {const}


@clause.register(Geq)
def _(const: Geq):
    return {const}


@clause.register(Eq)
def _(const: Eq):
    return {const}


@clause.register(Neq)
def _(const: Neq):
    return {const}


@clause.register(Not)
def _(const: Not):
    return clause(const.child)


@clause.register(And)
def _(const: And):
    result = set()
    for c in list(const.children):
        result = result.union(clause(c))
    return result


@clause.register(Eq)
def _(const: Eq):
    if isinstance(const.left, Formula):
        return clause(const.left).union(clause(const.right))
    return {const}


@clause.register(Or)
def _(const: Or):
    result = set()
    for c in list(const.children):
        result = result.union(clause(c))
    return result


@clause.register(Not)
def _(const: Not):
    result = set()
    return result.union(clause(const.child))


@clause.register(Implies)
def _(const):
    result = set()
    result = result.union(clause(const.left))
    result = result.union(clause(const.right))
    return result


@clause.register(Forall)
def _(const):
    return clause(const.const)


@clause.register(Integral)
def _(const):
    return set()


@singledispatch
def get_bools(formula: Formula) -> Set[Bool]:
    return set()


@get_bools.register(Bool)
def _(formula: Bool) -> Set[Bool]:
    return {formula}


@get_bools.register(UnaryFormula)
def _(const: UnaryFormula):
    is_non_leaf = isinstance(const, NonLeaf)
    if is_non_leaf:
        return get_bools(const.child)
    else:
        return set()


@get_bools.register(BinaryFormula)
def _(const: BinaryFormula):
    is_non_leaf = isinstance(const, NonLeaf)
    if is_non_leaf:
        result = set()
        result.update(get_bools(const.left))
        result.update(get_bools(const.right))
        return result
    else:
        if isinstance(const, Eq):
            result = set()
            result.update(get_bools(const.left))
            result.update(get_bools(const.right))
            return result
        return set()


@get_bools.register(MultinaryFormula)
def _(const: MultinaryFormula):
    is_non_leaf = isinstance(const, NonLeaf)
    if is_non_leaf:
        result = set()
        for c in const.children:
            result.update(get_bools(c))
        return result
    else:
        return set()
