"""Repeated guards keep their ordered resets and destinations."""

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
  jump: true => (and (to' = 1) (modeId' = 1) (x' = FIRST));
        true => (and (to' = 2) (modeId' = 2) (x' = 2));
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
        model.init_mode = 0
        module = model.modules[0]
        transitions = module_transitions(module)
        self.assertEqual([target for _, _, target in transitions], [1, 2])
        self.assertEqual(len(module["jump"]), 1)
        self.assertEqual(list(module["jp_d"].values()), [2])
        model.gen_reach_condition()
        jumps, tracks = model.make_jump_consts(0)
        self.assertEqual([track.id for track in tracks], ["m_0@jump^0_0", "m_0@jump^1_0", "m_0@jump^2_0",
                                                    "m_1@jump^0_0", "m_2@jump^0_0"])
        self.assertTrue(can_take(model, jumps[0], 1, 1))
        self.assertTrue(can_take(model, jumps[0], 2, 2))
        self.assertFalse(can_take(model, jumps[0], 1, 2))
        self.assertFalse(can_take(model, jumps[0], 2, 1))
        candidates = ExplicitPathProvider().candidates(model, 1)
        self.assertEqual([candidate.transitions for candidate in candidates],
                         [(TransitionChoice(0, 0, 1),), (TransitionChoice(0, 1, 2),),
                          (TransitionChoice(0, 2, 0),)])
        for candidate, value in zip(candidates[:2], (1, 2)):
            self.assertTrue(can_take(model, candidate.constraint, value, value))
            self.assertFalse(can_take(model, candidate.constraint, 3 - value, value))

        model.gen_stl_condition()
        self.assertEqual(ExplicitPathProvider().candidates(model, 1), candidates)
        self.assertEqual(model.make_jump_consts(0)[1], tracks)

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

    def test_destination_metadata_does_not_add_a_symbolic_reset(self):
        source = SOURCE.replace("(modeId' = 1) ", "").replace("(modeId' = 2) ", "")
        model, _ = parse(source)
        model.init_mode = 0
        model.gen_reach_condition()
        jumps, _ = model.make_jump_consts(0)
        self.assertTrue(can_take(model, jumps[0], 2, 1))
        candidate = ExplicitPathProvider().candidates(model, 1)[0]
        self.assertFalse(can_take(model, candidate.constraint, 2, 1))

    def test_unlabeled_duplicate_does_not_inherit_previous_target(self):
        model, _ = parse(SOURCE.replace("(and (to' = 2) (modeId' = 2) (x' = 2))", "(x' = 2)"))
        self.assertEqual([target for _, _, target in module_transitions(model.modules[0])], [1, None])
        self.assertEqual(model.modules[0]["jp_d"], {})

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
            self.assertEqual([target for _, _, target in module_transitions(restored[1][0])], [1, 2])
            del payload[1][0]["transitions"]
            dump_artifact(path, payload)
            restored = load_artifact(path)
            self.assertEqual([target for _, _, target in module_transitions(restored[1][0])], [2])
            payload[1][0]["transitions"] = ((model.init, model.init, "invalid"),)
            with self.assertRaisesRegex(ArtifactFormatError, "jump target"):
                dump_artifact(path, payload)

    def test_raw_wat_linear_fixture_keeps_sixteen_transitions(self):
        path = Path(__file__).with_name("benchmarks") / "wat-linear" / "wat.model"
        model, *_ = ModelVisitor().get_parse_tree(path)
        self.assertEqual([len(module_transitions(module)) for module in model.modules], [4, 4, 4, 4])
        model.gen_reach_condition()
        self.assertEqual(len(model.make_jump_consts(0)[1]), 20)


if __name__ == "__main__":
    unittest.main()
