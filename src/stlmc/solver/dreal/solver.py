import os
import re
import subprocess
import tempfile
import threading
import time
from decimal import Decimal

from ...constraints.analysis import get_vars
from ...constraints.boolean_simplification import propagate_boolean_constants
from ...constraints.constraints import (
    Bool, Eq, Function, Geq, Gt, Int, Integral, Leq, Lt, Ode, Real, RealVal,
)
from ...constraints.encoding_helpers import clause
from ...constraints.substitution import substitution
from ...utils.smt2_output import is_enabled, write_smt2
from ...utils.statistics import query_size
from ..common.job import SolverJob
from ..common.result import SolveResult, SolverStatus
from ..common.solver import JobSolver
from .converter import DRealConverter
from .eval import DRealEvaluator
from .options import get_dreal_solver_args


class dRealSolver(JobSolver):
    def __init__(self, config=None):
        super().__init__(config)
        self.converter = DRealConverter()

    def add_reset_cond(self, bound: int):
        result = list()
        result.append(Eq(Real("tau_" + str(0)), Real("g@clock_0_0")))
        for i in range(1, bound + 2):
            result.append(Eq(Real("tau_" + str(i)), Real("g@clock_" + str(i - 1) + "_t")))
            if i < bound + 1:
                result.append(Eq(Real("g@clock_" + str(i) + "_0"), Real("g@clock_" + str(i - 1) + "_t")))
        return result

    def get_declared_variables(self, const, time_horizon: float, time_bound: float):
        declare_list = list()
        all_vars = set()
        clause_set = clause(const)
        variable_range = list()
        for c in clause_set:
            possible_range = isinstance(c, Eq) or isinstance(c, Lt) or isinstance(c, Leq) or isinstance(c,
                                                                                                        Gt) or isinstance(
                c, Geq)
            if possible_range:
                if c.is_range:
                    variable_range.append(c)

        continuous_vars = set()
        time_vars = set()
        clock_vars = set()
        discrete_vars = set()
        integrals = set()
        consider_mode = set()
        global_clock = Real("g@clock")
        clock_vars.add(global_clock)
        # for i in consts:
        #     all_vars = all_vars.union(get_vars(i))
        all_vars = get_vars(const)
        for i in all_vars:
            if isinstance(i, Real) and i.id.rfind("_") != i.id.find("_"):
                continuous_vars.add(Real(i.id[0:i.id.find("_")]))
            elif isinstance(i, Real) and "tau_" in i.id:
                time_vars.add(i)
            elif isinstance(i, Real) and "time_" in i.id:
                pass
            elif isinstance(i, Integral):
                if isinstance(i.dynamics, Function):
                    # Closed-form dynamics are algebraic endpoint equations,
                    # not ODE right-hand sides.
                    continue
                if not i.current_mode_number in consider_mode:
                    consider_mode.add(i.current_mode_number)
                    arb_end = i.end_vector[0].id
                    arb_start = i.start_vector[0].id
                    e_ind = arb_end[arb_end.find("_"):]
                    s_ind = arb_start[arb_start.find("_"):]
                    gt_end = Real("g@clock" + e_ind)
                    gt_start = Real("g@clock" + s_ind)
                    new_start_vec = i.start_vector.copy()
                    new_end_vec = i.end_vector.copy()
                    new_start_vec.append(gt_start)
                    new_end_vec.append(gt_end)

                    new_ode_var = i.dynamics.vars.copy()
                    new_ode_val = i.dynamics.exps.copy()
                    new_ode_var.append(Real(gt_start.id + "_t"))
                    new_ode_val.append(RealVal("1"))

                    new_ode = Ode(new_ode_var, new_ode_val)
                    new_integral = Integral(i.current_mode_number, new_end_vec, new_start_vec, new_ode)
                    # integrals.add(i)
                    integrals.add(new_integral)
            else:
                discrete_vars.add(i)

        var_range_dict = dict()
        clock_range_dict = dict()

        for i in continuous_vars:
            var_range_dict[i.id] = ("[", -99999, 99999, "]")
        for i in time_vars:
            var_range_dict[i.id] = ("[", 0, time_bound, "]")
        for i in clock_vars:
            clock_range_dict[i.id] = ("[", 0, time_bound, "]")
        for i in variable_range:
            if i.left.id.find("_") == i.left.id.rfind("_"):
                str_id = i.left.id
            else:
                str_id = i.left.id[0:i.left.id.find("_")]
            (left_strict, lower, upper, right_strict) = var_range_dict[str_id]
            if isinstance(i, Lt) or isinstance(i, Leq):
                upper = float(i.right.value)
                if isinstance(i, Lt):
                    left_strict = "("
            else:
                lower = float(i.right.value)
                if isinstance(i, Gt):
                    right_strict = ")"
            var_range_dict[str_id] = (left_strict, lower, upper, right_strict)

        # get max bound
        max_bound = -1
        for i in time_vars:
            if "tau_" in i.id:
                cur_bound = int(i.id[i.id.find("_") + 1:])
                if cur_bound > max_bound:
                    max_bound = cur_bound - 1

        for ki in range(0, max_bound + 1):
            time_range = "(declare-fun time_{} () Real [0, {}])".format(ki, time_horizon)
            declare_list.append(time_range)

        # add_reset_cond() references every boundary tau, even when an
        # intermediate tau does not otherwise occur in const.  Declare the
        # complete sequence instead of only the tau variables returned by
        # get_vars(const).
        for ki in range(0, max_bound + 2):
            declare_list.append(
                "(declare-fun tau_{} () Real [0, {}])".format(ki, time_bound)
            )

        # continuous variables declaration
        for i in var_range_dict:
            (left_strict, lower, upper, right_strict) = var_range_dict[i]
            range_str = "[{}, {}]".format(lower, upper)
            if not ("tau_" in i):
                sub_result = "(declare-fun " + i + " () Real "
                sub_result = sub_result + range_str + ")"
                declare_list.append(sub_result)
                for j in range(max_bound + 1):
                    sub_result = "(declare-fun " + i + "_" + str(j) + "_0 () Real " + range_str + ")"
                    declare_list.append(sub_result)
                    sub_result = "(declare-fun " + i + "_" + str(j) + "_t () Real " + range_str + ")"
                    declare_list.append(sub_result)

        # time variables declaration
        for i in clock_range_dict:
            (left_strict, lower, upper, right_strict) = clock_range_dict[i]
            range_str = "[{}, {}]".format(lower, upper)
            declare_list.append("(declare-fun " + i + " () Real " + range_str + ")")

        for ki in range(0, max_bound + 1):
            for i in clock_range_dict:
                (left_strict, lower, upper, right_strict) = clock_range_dict[i]
                range_str = "[{}, {}]".format(lower, upper)
                declare_list.append("(declare-fun " + i + "_" + str(ki) + "_0 () Real " + range_str + ")")
                declare_list.append("(declare-fun " + i + "_" + str(ki) + "_t () Real " + range_str + ")")

        # discrete variables declaration
        for i in discrete_vars:
            op = {Real: "Real", Bool: "Bool", Int: "Int"}
            type_str = op[type(i)]
            if "currentMode_" in i.id:
                type_str = "Int"
            sub_result = "(declare-fun " + i.id + " () " + type_str + ")"
            sub_result = sub_result.replace("{", "@")
            sub_result = sub_result.replace("}", "@")
            sub_result = sub_result.replace(",", "@")
            declare_list.append(sub_result)

        # ode declaration
        sub_dict = dict()
        for i in var_range_dict:
            for j in range(max_bound + 1):
                sub_dict[Real(i + "_" + str(j) + "_0")] = Real(i)
                sub_dict[Real(i + "_" + str(j) + "_t")] = Real(i)

        for cur_integral in integrals:
            sub_result = "(define-ode flow_" + str(int(cur_integral.current_mode_number) + 1) + " ("
            for i in range(len(cur_integral.dynamics.exps)):
                cur_id = cur_integral.end_vector[i].id[0:cur_integral.end_vector[i].id.find("_")]
                cur_exp = substitution(cur_integral.dynamics.exps[i], sub_dict)
                sub = "(= d/dt[" + cur_id + "] (" + self.converter.convert(cur_exp) + "))"
                sub_result = sub_result + " " + sub
            sub_result = sub_result + "))"
            declare_list.append(sub_result)

        return declare_list, max_bound

    @staticmethod
    def _smt2_text(declares, results, reset_dreal):
        lines = ["(set-logic QF_NRA_ODE)", *declares]
        lines.append("(assert (and{}))".format(
            "".join(" " + result for result in results)
        ))
        lines.append("(assert (and{}))".format(
            "".join(" " + reset for reset in reset_dreal)
        ))
        lines.extend(["(check-sat)", "(exit)"])
        return "\n".join(lines) + "\n"

    def _solver_input(self, content, query_name):
        if is_enabled(self.config):
            path = write_smt2(
                self.config, "dreal", query_name, content
            )
            return [path], None
        fd, path = tempfile.mkstemp(prefix="stlmc-dreal-", suffix=".smt2")
        os.close(fd)
        try:
            with open(path, "w") as smt2_file:
                smt2_file.write(content)
        except Exception:
            os.unlink(path)
            raise
        return [path], path

    def _prepare_solver_command(self, const, query_name):
        dreal_section = self.config.get_section("dreal")
        common_section = self.config.get_section("common")
        time_horizon = float(common_section.get_value("time-horizon"))
        time_bound = float(common_section.get_value("time-bound"))

        declares, bound = self.get_declared_variables(
            const, time_horizon, time_bound
        )
        # Keep declarations/bound discovery from the original query, even if
        # propagation removes all references to a flow or a clock.
        results = [self.converter.convert(propagate_boolean_constants(const))]
        reset_dreal = [self.converter.convert(item) for item in self.add_reset_cond(bound)]
        input_args, cleanup_path = self._solver_input(
            self._smt2_text(declares, results, reset_dreal), query_name
        )
        command = [
            dreal_section.get_value("executable-path"),
            *input_args,
            *get_dreal_solver_args(dreal_section),
            "--short_sat",
            "--model",
        ]
        return command, cleanup_path

    @staticmethod
    def _parse_solver_output(returncode, stdout, stderr):
        stdout_text = stdout.decode(errors="replace")
        stderr_text = stderr.decode(errors="replace")
        error_message = None
        delta = None
        if returncode != 0:
            result = SolverStatus.UNKNOWN
            error_message = "dReal exited with {}: {}".format(
                returncode, stderr_text.strip()
            )
        elif stdout_text.startswith("Solution:\n"):
            result = SolverStatus.SAT
            precision = re.search(
                r"(?m)^delta-sat[ \t]+with[ \t]+delta[ \t]*=[ \t]*"
                r"((?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?)[ \t]*$",
                stdout_text,
            )
            if precision:
                delta = str(Decimal(precision.group(1)).normalize())
        elif re.search(r"(?m)^[ \t]*unsat[ \t]*$", stdout_text):
            result = SolverStatus.UNSAT
        else:
            result = SolverStatus.UNKNOWN
            error_message = "unrecognized dReal output: {}".format(
                (stdout_text + "\n" + stderr_text).strip()
            )

        model_text = (
            stdout_text[len("Solution:\n"):]
            if stdout_text.startswith("Solution:\n") else ""
        )
        model_lines = [
            line for line in (model_text + "\n" + stderr_text).splitlines()
            if line
        ]
        assignment = DRealEvaluator(
            model_lines, sat_kind="delta-sat" if result is SolverStatus.SAT else "sat",
            delta=delta,
        )
        return SolveResult(result, assignment, error=error_message)

    @staticmethod
    def _cleanup_solver_input(path):
        if path is None:
            return
        for generated_path in (path, path + ".model"):
            try:
                os.unlink(generated_path)
            except FileNotFoundError:
                pass

    def submit(self, const, on_complete=None, query_name=""):
        from .runtime import validate_dreal_runtime
        dreal_config = self.config.get_section("dreal")
        runtime = validate_dreal_runtime(dreal_config.get_value("executable-path"))
        dreal_config.set_value("executable-path", runtime["executable"])
        job = SolverJob(on_complete)
        formula_size = query_size(const, enabled=self.collect_query_size)
        command, cleanup_path = self._prepare_solver_command(const, query_name)
        parallel_s_time = time.monotonic()
        proc = subprocess.Popen(
            command,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=os.name == "posix")
        check_sat_thread = threading.Thread(target=self.parallel_check_sat,
                                            args=(job, proc, parallel_s_time,
                                                  cleanup_path, formula_size))
        check_sat_thread.daemon = True
        job.set_worker(
            proc,
            process_group=os.name == "posix",
            completion_worker=check_sat_thread,
        )
        check_sat_thread.start()

        return job

    def parallel_check_sat(self, job, proc: subprocess.Popen,
                           start_time=None, cleanup_path=None, formula_size=0):
        if start_time is None:
            start_time = time.monotonic()
        try:
            stdout, stderr = proc.communicate()
            solve_result = self._parse_solver_output(
                proc.returncode, stdout, stderr
            )
        except Exception as error:
            error_message = "parallel worker error: {}".format(error)
            solve_result = SolveResult(
                SolverStatus.UNKNOWN, DRealEvaluator([]), error=error_message
            )
        finally:
            self._cleanup_solver_input(cleanup_path)
            elapsed = time.monotonic() - start_time
            solve_result = SolveResult(
                solve_result.status, solve_result.assignment,
                elapsed, solve_result.error, formula_size,
            )
            job.complete(solve_result)
