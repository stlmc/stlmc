import time
from typing import Dict, List, Optional, Set, Tuple

from ..constraints.constraints import (
    And, Bool, BoolVal, Eq, Formula, Not,
)
from ..constraints.analysis import size_of_tree
from ..constraints.encoding_helpers import clause
from ..constraints.substitution import substitution
from ..execution.runner import Algorithm, NormalRunner, ParallelAlgRunner
from ..objects.configuration import Configuration
from ..objects.goal import Goal, ReachGoal
from ..objects.model import Model, StlMC
from ..solver.abstract_solver import JobSolver, SolverStatus
from ..utils.print import Printer
from ..utils.interrupt import raise_if_interrupted
from ..application.result import AlgorithmResult, SearchStatus
from ..application.options import RunOptions
from ..encoding.batching import partitioned_candidate_batch_formula
from ..encoding.fully_stable_partition import FullyStablePartitionEncoding
from ..encoding.fully_stable_stl import (
    calc_sub_formulas, ordered_sub_formulas, final, is_proposition, k_depth_stl_consts,
    prepare_fully_stable_stl_formula, stl_depth_components, sub_formula,
    symbolic_goal,
)
from ..encoding.path import PathProvider, SymbolicPathProvider
from ..encoding.rate import RateEncoding
from ..encoding.time import segment_duration_bounds
from ..encoding.symbolic_discrete import (
    chi, formula_id, reach_checks_at_depth, reach_time_ordering, rho,
    symbolic_inf, symbolic_sup, time_ordering,
)
from .scenario_refinement import (
    assert_and_track_assignment, boolean_core_assignments, definitions_for_selected_modes,
    evaluated_arithmetic_literals, is_temporal_auxiliary,
    relevant_boolean_abstract_links,
    scenario_enumeration_finished,
)
from ..encoding.symbolic_ids import (
    depth2bound, inv_index_info, rename, type1_index_info, type1_info,
    type2_index_info, type2_info, v_type1_info, v_type2_info,
)
from ..encoding.path_decoding import assn2path, get_bools, pick_time_and_props
from ..encoding.model_linking import (
    contradiction_gen, contradiction_gen_inv, is_mode_variable, path2const,
    time_path2const,
)
from .shared_stl import (
    bounded_proposition_matching,
    bounded_stl_formula as k_size_stl_formula,
    bounded_stl_formula_from_threshold as k_size_stl_formula_from_threshold,
)


class TwoStepAlgorithm(Algorithm):
    """Enumerate abstract scenarios and check their continuous refinements."""
    def __init__(self, path_provider: PathProvider = None,
                 scenario_solver_factory=None, options=None,
                 core_solver_factory=None):
        if scenario_solver_factory is None:
            raise ValueError("scenario_solver_factory is required")
        self.scenario_solver_factory = scenario_solver_factory
        if core_solver_factory is None:
            from ..solver.solver_factory import SolverFactory
            core_solver_factory = SolverFactory().generate_formula_solver_factory(role="core")
        self.core_solver_factory = core_solver_factory
        self.scenario_solver = scenario_solver_factory("QF_LRA")
        self.minimize_solver = core_solver_factory("QF_LRA")

        self.clause_set: Set[Formula] = set()
        self.run_queue = set()
        self.runner = None
        self.debug_name = ""
        self.last_scenario_count = 0
        self.path_provider = path_provider or SymbolicPathProvider()
        self.options = options

    def clear(self):
        self.scenario_solver = self.scenario_solver_factory("QF_LRA")
        self.minimize_solver = self.core_solver_factory("QF_LRA")
        self.clause_set.clear()

    def set_debug(self, msg: str):
        self.debug_name = msg

    def run(self, model: Model, goal: Goal, goal_prop_dict: Dict, config: Configuration,
            solver: JobSolver, printer: Printer):
        total_time = 0.0
        options = self.options or RunOptions.from_configuration(config)
        bound = options.bound
        time_bound = options.time_bound
        delta = options.threshold
        core = options.parallel_core
        solver_batch_size = options.solver_batch_size
        is_generalized = not options.concrete
        smt_preprocess = options.smt_preprocess
        if self.runner is not None:
            self.runner.kill_all()

        self.clear()
        is_reach = isinstance(goal, ReachGoal)
        if is_reach:
            model = goal.observe(model, goal_prop_dict, delta)
        model.boolean_abstract.clear()
        rates = (RateEncoding(model.modules, model.const_dict)
                 if is_generalized and isinstance(model, StlMC) else None)
        timing_probes = (
            is_reach and rates is not None and rates.has_common_rates
            and options.solver == "dreal" and options.time_horizon > 0
            and callable(getattr(self.scenario_solver, "propose_reach_times", None))
        )
        if options.parallel and (core > 1 or not timing_probes):
            self.runner = ParallelAlgRunner(core, timing_probes=timing_probes)
        else:
            self.runner = NormalRunner()

        finished_bound = bound

        # depth = int(bound) * 2
        tau_max = float(time_bound)

        if is_reach:
            model.gen_reach_condition()
        else:
            model.gen_stl_condition()

        if not is_reach:
            stl_formula = prepare_fully_stable_stl_formula(
                goal, goal_prop_dict, float(delta),
                options.use_unary_bounded_temporal_form,
            )

            sub_formulas = ordered_sub_formulas(stl_formula)
            partition_encoding = FullyStablePartitionEncoding(sub_formulas)

            initial_stl_f = chi(1, 1, stl_formula)
        else:
            initial_stl_f = BoolVal("True")
            sub_formulas = set()
            partition_encoding = FullyStablePartitionEncoding(sub_formulas)

        # Algorithm 2 abstracts only flow and invariant constraints.  The
        # legacy tracking equality for init is metadata, not part of Psi.
        initial_model_f, _ = model.init_consts()

        self.scenario_solver.add(initial_stl_f)
        self.scenario_solver.add(initial_model_f)
        self.minimize_solver.add(
            Not(And([
                initial_model_f, initial_stl_f, Bool("unsat@0")
            ]))
        )
        self.minimize_solver.push()
        self.minimize_solver.add(Bool("unsat@0"))

        self.clause_set.update(clause(And([
            initial_model_f, initial_stl_f
        ])))

        # stl
        stl_consts = []
        stl_time_consts = []

        # model
        model_consts = []
        rate_equalities: List[Formula] = []
        max_bound = int(bound)
        max_depth = max_bound + int(is_reach)
        bound_started = time.monotonic()
        bound_scenarios = 0
        bound_size = 0
        for b in range(max_depth + 1):
            raise_if_interrupted()

            # generate model consts
            # Step tracking maps expose exact jumps to the explicit-path
            # provider, but are not solver constraints and must not inflate
            # the reported size of the paper encoding.
            # The outgoing step is available at the next depth. A reach
            # query refines only the flows before the accepting state.
            active_abstraction = model.boolean_abstract.copy() if is_reach else model.boolean_abstract
            model_f_k, _ = model.k_step_consts(b)
            model_f_k_final, _ = model.k_step_consts(b, is_final=True)
            model_consts.append(model_f_k)
            if rates is not None and rates.has_rates:
                # The equations constrain this segment only, before any reset.
                # Keep them out of clause_set, core minimization and refinement.
                self.scenario_solver.add(rates.segment_constraints(b))
                if timing_probes:
                    rate_equalities.append(rates.common_constraints(b))

            if not is_reach:
                # corresponding stl depth
                # b -> 2 * b + 1 and 2 * b + 2
                stl_f_k_children, stl_f_k_time_children, final_f_k = (
                    stl_depth_components(
                        sub_formulas, range(2 * b + 1, 2 * b + 3), tau_max
                    )
                )

                time_order_const = time_ordering(2 * b + 2, tau_max)

                assert final_f_k is not None
                stl_f_k = And(stl_f_k_children)
                time_f_k = And(stl_f_k_time_children)

                stl_consts.append(stl_f_k)
                stl_time_consts.append(time_f_k)
                partition_encoding.extend_to(2 * (b + 1))
                partition_const = partition_encoding.formula()
            else:
                stl_f_k = BoolVal("True")
                time_f_k = BoolVal("True")
                stl_consts.append(BoolVal("True"))
                stl_time_consts.append(BoolVal("True"))
                # Keep the accepting state in every concrete query.
                final_f_k = And([model.reached_at(b), model_f_k_final])
                model_f_k_final = BoolVal("True")
                time_order_const = BoolVal("True")
                partition_const = BoolVal("True")
            duration_const = segment_duration_bounds(b, options.time_horizon)
            time_order_const = And([time_order_const, duration_const])
            shared_size = (
                acc_size(model_consts) + acc_size(stl_consts) + acc_size(stl_time_consts)
                + size_of_tree(stl_f_k) + size_of_tree(time_f_k)
                + size_of_tree(time_order_const) + size_of_tree(partition_const)
            )

            path_candidates = self.path_provider.candidates(model, b)
            timing_context = None
            if timing_probes:
                timing_context = (
                    options.time_horizon,
                    And([initial_model_f, time_order_const, *rate_equalities]),
                )
            checks = reach_checks_at_depth(b, max_bound) if is_reach else ((b, False),)
            for check_index, (reported_bound, at_deadline) in enumerate(checks):
                finished_bound = reported_bound
                final_check = final_f_k
                if is_reach:
                    terminal_jump = model.declared_jump_to(b) if at_deadline else None
                    final_check = And([
                        final_f_k,
                        reach_time_ordering(2 * b + 2, tau_max, terminal_jump=terminal_jump),
                    ])
                bound_size = max(bound_size, shared_size + size_of_tree(final_check))
                last_check = check_index == len(checks) - 1
                for path_offset, path_candidate in enumerate(path_candidates):
                    is_last_path = path_offset == len(path_candidates) - 1
                    result, result_model, scenario_time = self.scenario_check(
                        model, b, tau_max, sub_formulas,
                        model_consts, stl_consts, stl_time_consts,
                        model_f_k_final, final_check, time_order_const,
                        partition_const,
                        solver, printer, solver_batch_size,
                        explicit_path=path_candidate.constraint,
                        finalize_bound=last_check and is_last_path,
                        is_generalized=is_generalized,
                        smt_preprocess=smt_preprocess,
                        duration_const=duration_const,
                        active_abstraction=active_abstraction,
                        timing_context=timing_context,
                        reported_bound=reported_bound,
                    )
                    total_time += scenario_time
                    bound_scenarios += self.last_scenario_count
                    elapsed = total_time
                    if not result:
                        result, result_model = self.runner.wait_and_check_sat(
                            lambda completed: printer.scenario_progress(
                                reported_bound, **self.runner.progress_snapshot()
                            )
                        )
                        elapsed = self.runner.time
                    if result:
                        sat_kind = getattr(result_model, "sat_kind", "sat")
                        is_candidate = sat_kind == "delta-sat"
                        witness_label = "witness" if is_reach else "counterexample"
                        legacy_status = "True" if is_reach else "False"
                        printer.bound_finished(
                            reported_bound, sat_kind, time.monotonic() - bound_started,
                            scenarios=bound_scenarios, constraint_size=bound_size,
                            found_scenario=self.runner.winning_scenario,
                            witness_label="candidate" if is_candidate else witness_label,
                        )
                        return AlgorithmResult(
                            SearchStatus.CANDIDATE_FOUND if is_candidate else SearchStatus.WITNESS_FOUND,
                            elapsed, finished_bound, result_model.get_assignments(),
                            legacy_status="Unknown" if is_candidate else legacy_status,
                            delta=getattr(result_model, "delta", None),
                        )
                # The deadline check for this reach bound uses the next depth.
                if is_reach and not at_deadline and path_candidates:
                    continue
                printer.bound_finished(
                    reported_bound, "unknown" if self.runner.had_unknown else "unsat",
                    time.monotonic() - bound_started,
                    scenarios=bound_scenarios,
                    constraint_size=bound_size,
                )
                self.runner.reset_progress()
                bound_started = time.monotonic()
                bound_scenarios = 0
                bound_size = 0
                if not path_candidates:
                    break
            if not path_candidates:
                # An explicit transition tree cannot regain paths at a larger
                # exact jump bound after its frontier becomes empty.
                break
        if self.runner.had_unknown:
            return AlgorithmResult(
                SearchStatus.UNKNOWN, total_time, finished_bound,
                legacy_status="Unknown",
            )
        return AlgorithmResult(
            SearchStatus.EXHAUSTED, total_time, finished_bound,
            legacy_status="False" if is_reach else "True",
        )

    # accumulated
    def scenario_check(self, model: Model, bound: int, tau_max, sub_formulas: Set[Formula],
                       acc_model: List[Formula], acc_stl: List[Formula], acc_stl_time: List[Formula],
                       model_f_k_final: Formula, stl_final: Formula, stl_time_order: Formula,
                       partition_const: Formula,
                       smt_solver: JobSolver, printer: Printer,
                       solver_batch_size: int,
                       explicit_path: Formula = BoolVal("True"),
                       finalize_bound=True,
                       is_generalized=True,
                       smt_preprocess=False,
                       duration_const=None,
                       active_abstraction=None,
                       timing_context: Optional[Tuple[float, Formula]] = None,
                       reported_bound=None):
        total_time = 0.0
        if reported_bound is None:
            reported_bound = bound
        if duration_const is None:
            duration_const = BoolVal("True")
        if active_abstraction is None:
            active_abstraction = model.boolean_abstract

        k_model_f = acc_model[bound]
        k_stl_f = acc_stl[bound]
        k_stl_time_f = acc_stl_time[bound]

        cur_minimize_var = Bool("unsat@{}".format(bound))
        next_minimize_var = Bool("unsat@{}".format(bound + 1))

        current_minimize_info = Eq(cur_minimize_var, And([
            model_f_k_final, k_stl_f, k_stl_time_f, stl_time_order,
            partition_const, explicit_path, next_minimize_var,
        ]))

        self.minimize_solver.pop()
        self.minimize_solver.push()
        self.minimize_solver.add(current_minimize_info)
        self.minimize_solver.add(next_minimize_var)
        # Terminal boundary definitions are shared context. Per-model
        # auxiliary values are fixed below and retained in refinement/blocking.
        self.minimize_solver.add(stl_final)
        # Psi_PAR is part of the full negated target, scenario generation,
        # and refinement; it is not assumed as core-minimization background.

        # n_symbolic_path: final, n_symbolic_path_next: non-final
        base_symbolic_path = And([
            model_f_k_final, k_stl_f, k_stl_time_f, stl_time_order,
        ])
        n_symbolic_path = And([base_symbolic_path, explicit_path])
        n_symbolic_path_next = And([k_model_f, k_stl_f, k_stl_time_f])

        is_reach = model.is_gen_reach_condition()
        if not is_reach:
            self.clause_set.update(clause(n_symbolic_path_next))
        # Explicit path constraints are fixed context, not scenario literals.
        # Keeping them out of the accumulated clause set prevents one path's
        # arithmetic literals from leaking into another path's refinement.
        self.clause_set.update(clause(base_symbolic_path))

        contra_v_const, contra_e_const = contradiction_gen(self.clause_set, sub_formulas, model)
        contra_v_inv = contradiction_gen_inv(active_abstraction)

        self.scenario_solver.push()
        self.scenario_solver.add(n_symbolic_path)
        self.scenario_solver.add(stl_final)
        self.scenario_solver.add(partition_const)
        self.scenario_solver.add(contra_v_const)
        self.scenario_solver.add(contra_e_const)
        self.scenario_solver.add(contra_v_inv)
        true = BoolVal("True")
        false = BoolVal("False")
        # Shared Fig. 9 matching also constrains false/unselected atoms used
        # through fixed auxiliary values and Psi_PAR. A positive-only core
        # path is not a complete refinement of the discrete signal.
        full_matching = bounded_proposition_matching(
            model, sub_formulas, 2 * (bound + 1)
        )
        counter = 0
        submitted = 0
        pending_candidates: List[Tuple[Formula, Formula]] = []
        pending_probes: List[Tuple[Formula, Formula]] = []
        pending_scenarios: List[int] = []
        def submit_pending_batch():
            nonlocal submitted
            if len(pending_candidates) == 0:
                return False, None

            first_scenario = pending_scenarios[0]
            last_scenario = pending_scenarios[-1]
            scenario_label = (
                first_scenario if first_scenario == last_scenario
                else "{}-{}".format(first_scenario, last_scenario)
            )
            self.runner.set_debug(
                "{}_b{:03d}{}_s{}".format(
                    self.debug_name, reported_bound,
                    "_deadline" if reported_bound != bound else "", scenario_label,
                )
            )
            # Multinary formulas retain the supplied list, so detach it before
            # clearing the pending batch.
            batch_candidates = list(pending_candidates)
            # Keep Psi_PAR and complete matching once around the candidate
            # disjunction, independent of which literals survive each core.
            shared_const = And([partition_const, full_matching])
            batch_formula = partitioned_candidate_batch_formula(
                batch_candidates, shared_const
            )
            timing_probe = (
                partitioned_candidate_batch_formula(pending_probes, shared_const)
                if pending_probes else None
            )
            batch_scenario_count = len(pending_candidates)
            self.runner.set_scenario(scenario_label, batch_scenario_count)
            pending_candidates.clear()
            pending_probes.clear()
            pending_scenarios.clear()

            self.runner.run(smt_solver, batch_formula, timing_probe=timing_probe)
            submitted += batch_scenario_count
            runner_result, runner_model = self.runner.check_sat()
            printer.scenario_progress(reported_bound, **self.runner.progress_snapshot())
            return runner_result, runner_model

        while True:
            raise_if_interrupted()
            scenario_s = time.monotonic()
            result = self.scenario_solver.check()
            raise_if_interrupted()
            scenario_e = time.monotonic()
            total_time += scenario_e - scenario_s
            # sat, find counterexample
            if result == SolverStatus.SAT:
                model_assignment, boolean_values, numeric_variables = self.scenario_solver.scenario_model()
                # pop final and time ordering constraints
                if is_generalized:
                    self.minimize_solver.push()

                    auxiliary_assignments = []
                    neg_dict: Dict[str, Eq] = dict()
                    bool_assignment_dict: Dict[str, Eq] = dict()
                    for variable, valuation in boolean_values.items():
                        if is_temporal_auxiliary(variable):
                            literal = Eq(variable, valuation)
                            auxiliary_assignments.append(literal)
                            self.minimize_solver.add(literal)
                            continue
                        track_id = "p@{}".format(variable.id)
                        bool_assignment_dict[track_id] = assert_and_track_assignment(
                            self.minimize_solver, variable, valuation, track_id
                        )
                        if valuation == true:
                            neg_dict[track_id] = Eq(variable, false)
                        else:
                            neg_dict[track_id] = Eq(variable, true)

                    real_dict = dict()
                    # Psi_PAR depends on shifted symbolic endpoints. Include
                    # those evaluated arithmetic atoms in the candidate core,
                    # without polluting the persistent model clause set used
                    # for contradiction learning across bounds.
                    minimization_clauses = self.clause_set.union(
                        clause(partition_const)
                    )
                    for literal in evaluated_arithmetic_literals(
                            minimization_clauses, numeric_variables, model_assignment):
                        track_id = "p@real_{}".format(id(literal.left))
                        real_dict[track_id] = literal
                        self.minimize_solver.track(literal, track_id)

                    minimize_s = time.monotonic()
                    minimize_result = self.minimize_solver.check()
                    raise_if_interrupted()
                    minimize_e = time.monotonic()
                    total_time += minimize_e - minimize_s

                    if minimize_result != SolverStatus.UNSAT:
                        self.minimize_solver.pop()
                        raise NotSupportedError(
                            "cannot construct an unsatisfiable scenario core"
                        )

                    unsat_cores = self.minimize_solver.unsat_core()

                    # remove tracking infos
                    picked_unsat_cores = set(unsat_cores)
                    self.minimize_solver.pop()
                    p_reals = picked_unsat_cores.difference(set(neg_dict.keys()))
                    core_bool_tracks = picked_unsat_cores.difference(p_reals)

                    # Preserve both polarities selected by the minimized core.
                    # Keeping only positive Boolean choices can make path_const
                    # broader than the scenario that was checked by dReal.
                    path_bool_consts = {
                        bool_assignment_dict[track_id] for track_id in core_bool_tracks
                    }
                    p_bools = pick_time_and_props(core_bool_tracks, sub_formulas)
                    path_real_consts = list(map(lambda p: real_dict[p],
                                                filter(lambda p: p in real_dict, [p_real for p_real in p_reals])))

                    path_const_children = list()
                    # The core is conditional on these values. Keep A with pi
                    # both in refinement and in Not(path_const) blocking:
                    # UNSAT under A does not rule out other auxiliary values.
                    path_const_children.extend(auxiliary_assignments)
                    path_const_children.extend(path_bool_consts)
                    path_const_children.extend(path_real_consts)

                    path_const = And(path_const_children)

                    _, extra_time_path = assn2path(p_bools, sub_formulas, tau_max)
                    extra_time_path_const = time_path2const(extra_time_path)

                    if smt_preprocess:
                        model_abstract_const = relevant_boolean_abstract_links(
                            active_abstraction,
                            And([
                                path_const, stl_final,
                                full_matching, extra_time_path_const,
                                explicit_path,
                            ]),
                            boolean_core_assignments(path_const),
                        )
                    else:
                        model_abstract_const = And([
                            Eq(v, definition) for v, definition in active_abstraction.items()
                        ])

                    # to avoid omitting range consts due to unsat core
                    range_consts = list(map(lambda t: t[0], [model.make_range_consts(d) for d in range(0, bound + 1)]))
                    range_const = And(range_consts)

                    # Split scenario-specific and shared constraints so an OR
                    # batch does not duplicate the full flow/invariant model.
                    if model.is_gen_reach_condition() and not smt_preprocess:
                        reduction_dict = dict()
                        for mac in model_abstract_const.children:
                            assert isinstance(mac, Eq)
                            reduction_dict[mac.left] = mac.right
                        scenario_part = substitution(
                            And([path_const, extra_time_path_const]),
                            reduction_dict,
                        )
                        common_part = substitution(
                            And([stl_final, range_const, explicit_path,
                                 duration_const]), reduction_dict
                        )
                    else:
                        scenario_part = And(
                            [path_const, extra_time_path_const]
                        )
                        common_part = And(
                            [stl_final, range_const, model_abstract_const,
                             explicit_path, duration_const]
                        )

                    pending_candidates.append((common_part, scenario_part))
                    if timing_context is not None:
                        time_horizon, time_base = timing_context
                        # Optimize over the algebraic core and the constant-rate
                        # endpoint equations. dReal checks the full candidate.
                        pins = self.scenario_solver.propose_reach_times(
                            bound, time_horizon, And([
                                time_base, path_const, extra_time_path_const,
                                stl_final, explicit_path, range_const,
                            ])
                        )
                        if pins is not None:
                            pending_probes.append((common_part, And([scenario_part, pins])))
                    pending_scenarios.append(counter)
                    self.runner.record_scenario_generated()
                    printer.scenario_progress(reported_bound, **self.runner.progress_snapshot())
                    runner_result, runner_model = (False, None)
                    if len(pending_candidates) >= solver_batch_size:
                        runner_result, runner_model = submit_pending_batch()
                    if runner_result:
                        self.last_scenario_count = submitted
                        return True, runner_model, self.runner.time

                    generalized_symbolic_path = Not(path_const)
                    self.scenario_solver.add(generalized_symbolic_path)
                    counter += 1

                else:
                    # Keep the complete discrete assignment. Real-valued model
                    # points are deliberately excluded: blocking a single real
                    # point would not make progress over a continuous domain.
                    # Preserve the truth values of arithmetic clauses instead,
                    # so the refinement describes the same symbolic region.
                    # An inactive mode can satisfy a range predicate at the
                    # start state. Its Forall would also require that mode to
                    # be active, contradicting the selected concrete path.
                    concrete_abstraction = definitions_for_selected_modes(
                        active_abstraction, model_assignment
                    )
                    concrete_literals = [
                        Eq(variable, valuation)
                        for variable, valuation in boolean_values.items()
                        if variable not in active_abstraction or variable in concrete_abstraction
                    ]
                    bool_ids = {"p@{}".format(variable.id) for variable in boolean_values}
                    concrete_literals.extend(evaluated_arithmetic_literals(
                        self.clause_set, numeric_variables, model_assignment
                    ))

                    if len(concrete_literals) == 0:
                        raise NotSupportedError("cannot construct a concrete scenario without Boolean choices")

                    concrete_path = And(concrete_literals)
                    p_bools = pick_time_and_props(bool_ids, sub_formulas)
                    _, extra_time_path = assn2path(p_bools, sub_formulas, tau_max)
                    extra_time_path_const = time_path2const(extra_time_path)
                    if smt_preprocess:
                        model_abstract_const = relevant_boolean_abstract_links(
                            concrete_abstraction,
                            And([
                                concrete_path, stl_final,
                                full_matching, extra_time_path_const,
                                explicit_path,
                            ]),
                            boolean_core_assignments(concrete_path),
                        )
                    else:
                        model_abstract_const = And(
                            [Eq(v, definition) for v, definition in concrete_abstraction.items()]
                        )
                    range_const = And(
                        [model.make_range_consts(depth)[0] for depth in range(0, bound + 1)]
                    )

                    if model.is_gen_reach_condition() and not smt_preprocess:
                        reduction_dict = {
                            mac.left: mac.right for mac in model_abstract_const.children
                            if isinstance(mac, Eq)
                        }
                        scenario_part = substitution(
                            And([concrete_path, extra_time_path_const]),
                            reduction_dict,
                        )
                        common_part = substitution(
                            And([stl_final, partition_const, range_const,
                                 explicit_path]), reduction_dict
                        )
                    else:
                        scenario_part = And(
                            [concrete_path, extra_time_path_const]
                        )
                        common_part = And(
                            [stl_final, partition_const, range_const,
                             model_abstract_const, explicit_path]
                        )

                    pending_candidates.append((common_part, scenario_part))
                    pending_scenarios.append(counter)
                    self.runner.record_scenario_generated()
                    printer.scenario_progress(reported_bound, **self.runner.progress_snapshot())
                    runner_result, runner_model = (False, None)
                    if len(pending_candidates) >= solver_batch_size:
                        runner_result, runner_model = submit_pending_batch()
                    if runner_result:
                        self.last_scenario_count = submitted
                        return True, runner_model, self.runner.time

                    # Exclude exactly this Boolean/discrete cube.
                    self.scenario_solver.add(Not(concrete_path))
                    counter += 1
            if result == SolverStatus.UNKNOWN:
                # Rechecking an unchanged incremental query cannot make
                # progress and otherwise spins forever.
                self.runner.had_unknown = True
            if scenario_enumeration_finished(result):
                break

        runner_result, runner_model = submit_pending_batch()
        if runner_result:
            self.last_scenario_count = submitted
            return True, runner_model, self.runner.time

        self.scenario_solver.pop()
        self.minimize_solver.pop()
        if finalize_bound:
            # For a reach query the outgoing step belongs to the next
            # bound. Its literals must not enter the current refinement.
            if is_reach:
                self.clause_set.update(clause(n_symbolic_path_next))
            self.scenario_solver.add(n_symbolic_path_next)
            self.minimize_solver.add(Eq(cur_minimize_var, And([
                k_model_f, k_stl_f, k_stl_time_f, next_minimize_var,
            ])))
            self.minimize_solver.push()
            self.minimize_solver.add(next_minimize_var)
        else:
            # Restore the assumption present before checking this path so the
            # next explicit path at the same bound starts from identical state.
            self.minimize_solver.push()
            self.minimize_solver.add(cur_minimize_var)

        self.last_scenario_count = submitted
        return False, None, self.runner.time


def acc_size(acc: List[Formula]):
    return size_of_tree(And(acc))
