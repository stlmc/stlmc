"""Repeated guards keep their ordered resets."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import z3

from stlmc.artifacts.codec import ArtifactFormatError, dump_artifact, load_artifact
from stlmc.constraints.constraints import Bool
from stlmc.encoding.path import ExplicitPathProvider, TransitionChoice
from stlmc.exceptions import NotSupportedError
from stlmc.objects.model import module_transitions
from stlmc.parser.model_visitor import ModelVisitor
from stlmc.solver.capability import model_requires_dreal, validate_model_solver_support
from stlmc.solver.z3 import z3Obj


SOURCE = """int modeId;
[0, 3] x;
{ mode: modeId = 0; inv: true; flow: d/dt[x] = 0;
  jump: true => (and (modeId' = 1) (x' = FIRST));
        true => (and (modeId' = 2) (x' = 2));
}
{ mode: modeId = 1; inv: true; flow: d/dt[x] = 0; jump: }
{ mode: modeId = 2; inv: true; flow: d/dt[x] = 0; jump: }
init: modeId = 0; x = 0;
proposition:
goal: reach modeId = 1;
"""


def parse(source=SOURCE):
    with TemporaryDirectory() as directory:
        path = Path(directory) / "input.model"
        path.write_text(source.replace("FIRST", "1"))
        model, _, goals, _ = ModelVisitor().get_parse_tree(path)
    return model, goals


def can_take(model, formula, target, reset):
    solver = z3.Solver()
    modes, _ = model.make_mode_consts(1)
    sources, _ = model.make_mode_consts(0)
    solver.add(z3Obj(formula), z3Obj(sources[0]), z3Obj(modes[target]), z3.Real("x_1_0") == reset)
    return solver.check() == z3.sat


class JumpTransitionsTest(unittest.TestCase):
    def test_symbolic_and_explicit_use_same_transition_indices(self):
        model, _ = parse()
        module = model.modules[0]
        transitions = module_transitions(module)
        self.assertEqual(len(transitions), 2)
        self.assertEqual(transitions[0][0], transitions[1][0])
        self.assertEqual(len(module["jump"]), 1)
        self.assertEqual(tuple(module["jump"].items()), transitions[1:])
        model.gen_reach_condition()
        jumps, tracks = model.make_jump_consts(0)
        self.assertEqual([track.id for track in tracks], ["m_0@jump^0_0", "m_0@jump^1_0", "m_0@jump^2_0",
                                                    "m_1@jump^0_0", "m_2@jump^0_0"])
        self.assertTrue(can_take(model, jumps[0], 1, 1))
        self.assertTrue(can_take(model, jumps[0], 2, 2))
        self.assertFalse(can_take(model, jumps[0], 1, 2))
        self.assertFalse(can_take(model, jumps[0], 2, 1))
        candidates = ExplicitPathProvider().candidates(model, 1)
        self.assertEqual(
            [candidate.transitions for candidate in candidates],
            [(TransitionChoice(0, jump, target),)
             for jump in range(2) for target in range(3)]
            + [(TransitionChoice(0, 2, 0),), (TransitionChoice(1, 0, 1),),
               (TransitionChoice(2, 0, 2),)],
        )
        for target in (1, 2):
            for value in (1, 2):
                self.assertEqual(
                    any(can_take(model, candidate.constraint, target, value)
                        for candidate in candidates),
                    can_take(model, jumps[0], target, value),
                )

        model.gen_stl_condition()
        self.assertEqual(ExplicitPathProvider().candidates(model, 1), candidates)
        self.assertEqual(model.make_jump_consts(0)[1], tracks)

    def test_partial_reset_allows_any_consistent_destination(self):
        source = SOURCE.replace("(and (modeId' = 1) (x' = FIRST))", "(x' = 1)")
        model, _ = parse(source)
        jumps, _ = model.make_jump_consts(0)
        candidates = ExplicitPathProvider().candidates(model, 1)
        for target in (1, 2):
            with self.subTest(target=target):
                self.assertTrue(can_take(model, jumps[0], target, 1))
                self.assertTrue(any(can_take(model, path.constraint, target, 1)
                                    for path in candidates))

    def test_direct_implicit_transition_keeps_actual_module(self):
        model, _ = parse(SOURCE.replace("mode: modeId = 1", "mode: modeId = 0"))
        _, tracks = model.make_jump_consts(0)
        continuation = tracks[Bool("m_0@jump^2_0")]
        self.assertEqual(continuation, model.keep_state(0))

        source_modes, _ = model.make_mode_consts(0)
        target_modes, _ = model.make_mode_consts(1)
        solver = z3.Solver()
        solver.add(z3Obj(continuation), z3Obj(source_modes[0]))
        solver.push()
        solver.add(z3Obj(target_modes[1]))
        self.assertEqual(solver.check(), z3.unsat)
        solver.pop()
        solver.add(z3Obj(target_modes[0]))
        self.assertEqual(solver.check(), z3.sat)

    def test_declared_to_is_an_ordinary_state_variable(self):
        model, _ = parse(SOURCE.replace("modeId", "to"))
        jumps, _ = model.make_jump_consts(0)
        self.assertTrue(can_take(model, jumps[0], 1, 1))
        self.assertFalse(can_take(model, jumps[0], 2, 1))

    def test_undeclared_to_is_rejected(self):
        for source in (
            SOURCE.replace("modeId' = 1", "to' = 1"),
            SOURCE.replace("(modeId' = 1)", "to'"),
            SOURCE.replace("init: modeId = 0", "init: to = 0"),
        ):
            with self.subTest(source=source):
                with self.assertRaisesRegex(NotSupportedError, "'to' is not declared"):
                    parse(source)

    def test_capability_check_includes_earlier_same_guard_reset(self):
        model, _ = parse(SOURCE.replace("FIRST", "sin(x)"))
        self.assertTrue(model_requires_dreal(model))
        with self.assertRaisesRegex(NotSupportedError, "sin"):
            validate_model_solver_support("z3", model)

    def test_artifact_round_trip_and_older_guard_maps(self):
        model, _ = parse()
        payload = ({}, model.modules, model.mode_var_dict, {}, model.range_dict, {},
                   model.init, "", 0, model.init, model.const_dict)
        with TemporaryDirectory() as directory:
            path = Path(directory) / "model.witness"
            dump_artifact(path, payload)
            restored = load_artifact(path)
            self.assertEqual(module_transitions(restored[1][0]),
                             module_transitions(model.modules[0]))
            del payload[1][0]["transitions"]
            dump_artifact(path, payload)
            restored = load_artifact(path)
            self.assertEqual(module_transitions(restored[1][0]),
                             tuple(model.modules[0]["jump"].items()))
            payload[1][0]["transitions"] = ((model.init, model.init, "invalid"),)
            with self.assertRaisesRegex(ArtifactFormatError, "transition"):
                dump_artifact(path, payload)

    def test_raw_wat_linear_fixture_keeps_sixteen_transitions(self):
        path = Path(__file__).with_name("benchmarks") / "wat-linear" / "wat.model"
        model, *_ = ModelVisitor().get_parse_tree(path)
        self.assertEqual([len(module_transitions(module)) for module in model.modules], [4, 4, 4, 4])
        model.gen_reach_condition()
        self.assertEqual(len(model.make_jump_consts(0)[1]), 20)


if __name__ == "__main__":
    unittest.main()
