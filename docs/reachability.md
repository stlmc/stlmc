# Reachability

STLmc checks whether some bounded trajectory of a hybrid automaton reaches
a state that satisfies a target predicate.

## Writing a query

A model can declare a reach target directly:

```text
goal:
    reach (and (temperature >= 70) (alarm = true));
```

Alternatively, `-reach` interprets a selected ordinary state goal as a reach
target:

```sh
stlmc system.model -goal f1 -reach
```

A reach target must be a state formula. STL temporal operators such as `<>`,
`[]`, `U`, and `R` are rejected because they describe traces rather than a
set of target states.

## Observer construction

For a system `H` and a target predicate `P`, STLmc composes `H` with an
observer `A` that has modes `init` and `goal`. The observer comes from
the construction in [SCP §6.3.2](https://doi.org/10.1016/j.scico.2025.103332).
The paper uses it to check an invariant STL formula on a trajectory through
a fixed horizon. The `reach` command checks a path ending at the target.

The observer starts in `goal` if `P` holds in a valid initial state. On a
system jump, an observer in `init` enters `goal` if `P` holds after the reset.
When `P` holds during a flow, the solver can place a continuation at that
time. The continuation keeps the system mode and state and lets the observer
enter `goal`.

For a path with `k` transitions, the SMT query combines the trajectory
constraints for the composed automaton with the condition that some mode
along the path has observer component `goal`. The path has `k + 1` mode positions,
corresponding to the paper's `n` indexed modes. For a reachability query,
the last position is the state where the witness ends.

$$
\Phi_{\mathrm{prefix}}^{H\parallel A}(k)
\;\land\;
\bigvee_{j=0}^{k}\bigl(m_j^A = \mathrm{goal}\bigr).
$$

STLmc represents the observer component with a Boolean flag. The last mode
of the path is where the flag becomes true and the witness ends.

## Discrete and time bounds

The discrete bound counts the boundaries between segments of the composed
path strictly before `time-bound`. A system jump and an observer transition
at that jump share one boundary. When the observer enters `goal` during a
flow, that observation creates a boundary of its own. At bound zero the
solver can accept a valid initial state. A witness ends when the observer
enters `goal`. The solver checks the mode's invariant and the variable
ranges in that state.

`time-horizon` caps each continuous segment. Suppose the system flows
without jumping and the target first holds at 30 seconds. With a 20-second
cap, the path needs a continuation before the target and another at the
observation time. The flows before the observation have positive duration.

A reach query accepts a valid target state in `[0, time-bound)` or the
state immediately after a declared jump at exactly `time-bound`. At the
time bound, the guard must hold at the flow endpoint. The solver applies
the reset and checks the target predicate, the destination invariant, and
the variable ranges in the resulting state at the same time. The last jump
takes place outside the discrete bound. A path that flows directly to
`time-bound` and jumps into the target can therefore be reachable at bound
zero. That flow still obeys `time-horizon`. STL evaluation uses the signal
over `[0, time-bound)`.

The configured `threshold` is applied to the reach target as a delta
relaxation. For example, with threshold `0.1`, `x >= 5` is checked as
`x >= 4.9`. This is the same robust relaxation convention used during normal
model checking.

Reachability uses the regular one-step or two-step BMC engine selected by
`two-step`. It supports CVC5, Z3, Yices, and dReal subject to each solver's formula
capabilities described in [Solver formula support](solver-formula-support.md).

The `path-strategy` option is independent of `two-step`. `symbolic` keeps all
mode and jump choices in the encoding, while `explicit` enumerates exact
transition paths first. Either path strategy can use direct one-step solving or
the two-step abstraction/refinement algorithm.

## Results and witnesses

| Status | Meaning |
| --- | --- |
| `reachable at bound k` | The solver found a witness with `k` transitions before `time-bound`. |
| `reachability candidate at bound k` | dReal returned a delta-satisfiable query. |
| `unreachable up to bound k` | The solver ruled out witnesses within the checked bounds. |
| `unknown up to bound k` | A solver could not decide one of the checks. |

With result generation enabled (`visualize = "true"` or `-visualize`),
STLmc saves a `.witness` assignment and a visualization `.cfg` for a witness
or a dReal candidate. The saved candidate records its delta-sat status.
STL model checking uses the `.counterexample` suffix.
