import abc

from ..constraints.constraints import (
    And, Bool, BoolVal, Eq, Forall, Geq, Gt, Int, Integral, Leq, Lt, Not, Or,
    Real, RealVal,
)
from ..constraints.model_transform import (
    make_dict, make_dictionary_for_invariant, make_new_dynamics,
)
from ..constraints.substitution import substitution


def module_transitions(module):
    """Return ordered (guard, reset, optional target index) records.

    An explicit sequence preserves repeated guards. Older callers and
    artifacts may still provide only the guard-keyed jump and target maps.
    """
    if "transitions" in module:
        return module["transitions"]
    targets = module.get("jp_d", {})
    return tuple((guard, reset, targets.get(guard)) for guard, reset in module["jump"].items())


class Model:
    def __init__(self):
        self.boolean_abstract = dict()
        self.range_dict = dict()

    @abc.abstractmethod
    def make_consts(self, bound):
        pass

    @abc.abstractmethod
    def k_step_consts(self, k: int, is_final=False):
        pass

    @abc.abstractmethod
    def init_consts(self):
        pass

    @abc.abstractmethod
    def gen_reach_condition(self):
        pass

    @abc.abstractmethod
    def gen_stl_condition(self):
        pass

    @abc.abstractmethod
    def is_gen_reach_condition(self):
        pass

    def clear(self):
        self.boolean_abstract = dict()


# empty model for formula_encoding
class EmptyModel(Model):
    def init_consts(self):
        return BoolVal("True")

    def make_consts(self, bound):
        # return any value
        return BoolVal("True")

    def k_step_consts(self, k: int, is_final=False):
        return BoolVal("True")

    def gen_reach_condition(self):
        pass

    def gen_stl_condition(self):
        pass

    def is_gen_reach_condition(self):
        pass


class StlMC(Model):
    def __init__(self, mode_var_dict, range_dict, const_dict, raw_prop_dict, modules, init,
                 init_mode=None, *, reach_target=None):
        super().__init__()
        # key : string, value : object
        self.mode_var_dict = mode_var_dict
        self.prop_dict = raw_prop_dict
        self.range_dict = range_dict
        self.const_dict = const_dict
        self.modules = modules
        self.init = init
        self._reach_target = reach_target
        self._reached = None
        if reach_target is not None:
            self._reached = Bool("reach@goal")
            self.mode_var_dict = {**mode_var_dict, self._reached.id: self._reached}
            self.init = And([init, Eq(self._reached, reach_target)])

        self.next_str = "##$%^&$%^&##'"
        self._next_variables = {
            variable: type(variable)(variable.id + self.next_str)
            for variable in (*self.mode_var_dict.values(), *range_dict)
        }
        # A flow split preserves the plant state. The observer can accept at
        # that split through the same update used on a declared jump.
        self._variable_point_transition = And([
            Eq(self._next_variables[variable], variable)
            for variable in (*mode_var_dict.values(), *range_dict)
        ])
        self.is_stl_reach = False
        self.init_mode = init_mode

    def with_reach_observer(self, target):
        """Build the product with a two-state observer for an untimed target."""
        return StlMC(
            self.mode_var_dict, self.range_dict, self.const_dict, self.prop_dict,
            self.modules, self.init, self.init_mode, reach_target=target,
        )

    def reached_at(self, bound):
        return Bool("{}_{}".format(self._reached.id, bound))

    def declared_jump_to(self, bound):
        """Identify a declared jump into a reachability state."""
        if self._reach_target is not None and bound > 0:
            return Bool(f"reach@jump_{bound}")
        return None

    def _reach_observer_update(self, bound):
        # The destination is the observed state on both declared jumps and
        # flow splits. On a jump this is the state after the plant reset.
        destination = make_dict(
            bound + 1, self.mode_var_dict, self.range_dict, self.const_dict, "_0",
        )
        hit = substitution(self._reach_target, destination)
        return Eq(self.reached_at(bound + 1), Or([self.reached_at(bound), hit]))

    def gen_reach_condition(self):
        self.is_stl_reach = True

    def gen_stl_condition(self):
        self.is_stl_reach = False

    def is_gen_reach_condition(self):
        return self.is_stl_reach

    @staticmethod
    def aux_make_range_const(var: Real, range):
        consts = list()
        (left_end, left, right, right_end) = range

        if left > -float('inf'):
            if left_end:
                chi = Geq(var, RealVal(float(left)), is_range=True)
            else:
                chi = Gt(var, RealVal(float(left)), is_range=True)
            consts.append(chi)
        if right < float('inf'):
            if right_end:
                chi = Leq(var, RealVal(float(right)), is_range=True)
            else:
                chi = Lt(var, RealVal(float(right)), is_range=True)
            consts.append(chi)
        return consts

    def make_range_consts(self, bound):
        result = list()
        for i in self.range_dict:
            init_var = Real(i.id + '_' + str(bound) + '_' + '0')
            end_var = Real(i.id + '_' + str(bound) + '_' + 't')

            init_const = self.aux_make_range_const(init_var, self.range_dict[i])
            end_const = self.aux_make_range_const(end_var, self.range_dict[i])

            result.extend(init_const)
            result.extend(end_const)
        range_const = And(result)
        # r@{ bound }
        track_v = Bool("r@{}".format(bound))
        track_dict = dict()
        track_dict[track_v] = range_const
        return range_const, track_dict

    def make_mode_consts(self, bound):
        track_dict = dict()
        mode_consts = list()
        substitute_dict = dict()
        op_dict = {'bool': Bool, 'int': Int, 'real': Real}

        for mode_var_id in self.mode_var_dict:
            mode_var = self.mode_var_dict[mode_var_id]
            # add bounded info
            substitute_dict[mode_var] = op_dict[mode_var.type](mode_var_id + "_" + str(bound))

        for module_index, mode_module in enumerate(self.modules):
            mode_const = mode_module["mode"]
            mode_cons_bound = substitution(mode_const, substitute_dict)

            # m_{ module index }@
            track_v = Bool("m_{}@const_{}".format(module_index, bound))
            visualize = Eq(Real('currentMode_' + str(bound)), RealVal(str(module_index)))
            mode_const = And([mode_cons_bound, visualize])

            track_dict[track_v] = mode_const
            mode_consts.append(mode_const)
        return mode_consts, track_dict

    def make_flow_consts(self, bound):
        integral_children = list()
        integral_object_list = list()
        substitute_dict = dict()
        op_dict = {'bool': Bool, 'int': Int, 'real': Real}

        for mode_var_id in self.mode_var_dict:
            mode_var = self.mode_var_dict[mode_var_id]
            # add bounded info
            substitute_dict[mode_var] = op_dict[mode_var.type](mode_var_id + "_" + str(bound))
        for module_index, mode_module in enumerate(self.modules):
            dynamics = mode_module["flow"]
            # mode_const_bound = substitution(mode_const, substitute_dict).children
            start_vector = list()
            end_vector = list()

            index = 0
            for exp in dynamics.exps:
                dyn_var_id = dynamics.vars[index].id
                start_vector.append(Real(dyn_var_id + "_" + str(bound) + "_0"))
                end_vector.append(Real(dyn_var_id + "_" + str(bound) + "_t"))
                index += 1
            new_dynamics = make_new_dynamics(dynamics, bound, self.mode_var_dict, self.range_dict, self.const_dict)
            integral = Integral(module_index, end_vector, start_vector, new_dynamics)
            bool_integral = Bool("newIntegral_" + str(module_index) + "_" + str(bound))
            self.boolean_abstract[bool_integral] = integral
            integral_object_list.append(integral)
            integral_children.append(bool_integral)
        return integral_children, integral_object_list

    def make_invariant_consts(self, bound, integrals):
        track_dict = dict()
        invariant_children = list()
        start_state = make_dict(
            bound, self.mode_var_dict, self.range_dict, self.const_dict, "_0",
        )

        for module_index, mode_module in enumerate(self.modules):
            invariant, atoms = make_dictionary_for_invariant(mode_module["inv"], {})
            integral = integrals[module_index]
            invariant_substitution = start_state.copy()
            for inv_index, (placeholder, atom) in enumerate(atoms.items()):
                track_v = Bool("m_{}@inv^{}_{}".format(module_index, inv_index, bound))
                # Keep every namespace component complete and delimited:
                # truncating bound/atom indices aliases 10 with 0/1 and
                # silently overwrites earlier Forall definitions.
                inv_boolean = Bool("invAtomicID_m{}_i{}_{}".format(
                    module_index, inv_index, bound,
                ))
                atom_at_start = substitution(atom, start_state)
                self.boolean_abstract[inv_boolean] = Forall(
                    integral.current_mode_number, Real('tau_' + str(bound + 1)),
                    Real('tau_' + str(bound)), atom_at_start, integral,
                )
                track_dict[track_v] = atom_at_start
                invariant_substitution[placeholder] = And([inv_boolean, atom_at_start])

            # Literal and Boolean mode conditions can remain in the
            # invariant even when there are no flow atoms.
            invariant_children.append(substitution(invariant, invariant_substitution))
        return invariant_children, track_dict

    def _jump_substitution(self, bound):
        mapping = make_dict(bound, self.mode_var_dict, self.range_dict, self.const_dict, "_t")
        next_values = make_dict(bound + 1, self.mode_var_dict, self.range_dict, {}, "_0")
        mapping.update({
            next_variable: next_values[variable]
            for variable, next_variable in self._next_variables.items()
        })
        return mapping

    def make_jump_consts(self, bound):

        all_jumps = list()
        track_dict = dict()
        substitute_dict = self._jump_substitution(bound)
        continuation = self.keep_state(bound)
        declared_jump = self.declared_jump_to(bound + 1)
        if declared_jump is not None:
            continuation = And([continuation, Not(declared_jump)])
        jump_selection = [] if declared_jump is None else [declared_jump]

        for module_index, mode_module in enumerate(self.modules):
            jump_sub_children = list()

            for jump_pre, jump_post, _ in module_transitions(mode_module):
                jump_flat = [jump_pre, *jump_selection]
                if isinstance(jump_post, And):
                    jump_flat.extend(jump_post.children)
                else:
                    # A reset can be a single equality (or another Boolean
                    # formula). Only conjunctions may be flattened here.
                    jump_flat.append(jump_post)
                jump_sub_children.append(substitution(And(jump_flat), substitute_dict))

            jump_sub_children.append(continuation)

            for jump_index, jump_const in enumerate(jump_sub_children):
                # m_{ module index }@jump^{ jump index }_{ bound }
                track_v = Bool("m_{}@jump^{}_{}".format(module_index, jump_index, bound))
                track_dict[track_v] = jump_const

            all_jumps.append(Or(jump_sub_children))
        return all_jumps, track_dict

    def make_consts(self, bound):
        result_child = list()
        result_track_child = list()

        # generate init dictionary
        init_const, init_track_const = self.init_consts()

        # append the initial constraint to result constraint
        result_child.append(init_const)
        result_track_child.append(init_track_const)

        # generate dictionary upto bound
        for k in range(bound):
            # make range constraint
            # and append it to the result
            k_step_const, track_const = self.k_step_consts(k)
            result_child.append(k_step_const)
            result_track_child.append(track_const)
        # add final constraints
        last_const, last_track_const = self.k_step_consts(bound, is_final=True)
        result_child.append(last_const)
        result_track_child.append(last_track_const)

        return And(result_child)

    def init_consts(self):
        init_dict = make_dict(0, self.mode_var_dict, self.range_dict, self.const_dict, "_0")
        init_const = substitution(self.init, init_dict)
        track_v = Bool("init")
        return init_const, Eq(track_v, init_const)

    def keep_state(self, index):
        """Constrain an internal boundary without consuming a model jump."""
        identity = substitution(self._variable_point_transition, self._jump_substitution(index))
        return And([
            Eq(Real(f"currentMode_{index}"), Real(f"currentMode_{index + 1}")),
            *identity.children,
        ])

    def _reach_terminal_state(self, bound, mode_consts):
        start_values = make_dict(
            bound, self.mode_var_dict, self.range_dict, self.const_dict, "_0",
        )
        end_values = make_dict(bound, {}, self.range_dict, {}, "_t")
        modes = [
            And([mode, substitution(module["inv"], start_values)])
            for mode, module in zip(mode_consts, self.modules)
        ]
        # Witnesses store a pair of endpoint assignments at every index.
        # For the terminal observation both endpoints denote the same state.
        return And([
            Or(modes),
            *(Eq(end_values[variable], start_values[variable]) for variable in self.range_dict),
        ])

    def k_step_consts(self, k: int, is_final=False):
        result_child = list()
        track_dict = dict()

        range_const, range_track_dict = self.make_range_consts(k)
        track_dict.update(range_track_dict)
        result_child.append(range_const)

        mode_consts, mode_track_dict = self.make_mode_consts(k)
        track_dict.update(mode_track_dict)

        if is_final and self._reach_target is not None:
            result_child.append(self._reach_terminal_state(k, mode_consts))
            track_const = And([Eq(variable, value) for variable, value in track_dict.items()])
            return And(result_child), track_const

        flow_consts, integral_object_list = self.make_flow_consts(k)
        inv_consts, inv_track_dict = self.make_invariant_consts(k, integral_object_list)
        track_dict.update(inv_track_dict)
        if is_final:
            jump_consts = None
        else:
            jump_consts, jump_track_dict = self.make_jump_consts(k)
            track_dict.update(jump_track_dict)
            if self._reach_target is not None:
                result_child.extend([Not(self.reached_at(k)), self._reach_observer_update(k)])

        module_consts_children = list()
        for module_index, _ in enumerate(self.modules):
            sub_result = list()
            sub_result.append(mode_consts[module_index])
            sub_result.append(flow_consts[module_index])
            sub_result.append(inv_consts[module_index])
            if jump_consts is not None:
                sub_result.append(jump_consts[module_index])
            module_consts_children.append(And(sub_result))

        result_child.append(Or(module_consts_children))

        track_const = And([Eq(v, track_dict[v]) for v in track_dict])
        return And(result_child), track_const
