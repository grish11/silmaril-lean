# Read, write and race observations for WHILE

Import [`Silmaril.Logic.WhileInstitution.Effects.Thms`][thms]. The
[contract][defs] depends only on Lean's `Init`. An adapter supplies a map
`o` from execution indices to observations and a predicate `A` selecting
the admitted indices. The same map is used on both sides of a refinement.

## What counts as an effect or a race?

`May o A .read x` asks whether some admitted execution contains a read of
`x`. `Must o A .read x` asks whether each admitted execution contains one.
Use `.write` for writes. The occurrence and thread may differ between
executions. On an empty domain all must-claims hold and all may-claims fail.
`must_implies_may` requires an admitted index.

Each event is one shared access with a thread, kind and resource. A semantic
race at `x` requires two events **in one execution** on `x`, at least one
write, distinct threads and neither event before the other. The strict
order is irreflexive and transitive. The adapter must retain any order
between accesses induced through omitted events, such as synchronization.
`MayRace` quantifies existentially over admitted executions. `RaceFree`
excludes such witnesses at the queried resource.

A static footprint `F t k x` records possible accesses by thread.
`StaticMayRace F x` tests the same resource and kind conflict across
distinct threads, treating all such threads as potentially parallel.
`Covers o A F` requires every admitted access to be recorded.
`mayRace_static` and `raceFree_of_no_warning` give the sound implications
under that premise. Even the smallest covering summary, `footprint o A`,
forgets order and co-occurrence. In the [examples][examples],
`ordered_warning` orders the write before the read. In `exclusive_warning`
the two accesses occur in different executions. Both summaries warn.

## Restricting or relabeling observations

With `Refines A B` (A ⊆ B), the following implications hold at each resource.

| Claim | Direction | Theorem |
| --- | --- | --- |
| May read or write | A → B | `may_mono` |
| Must read or write | B → A | `must_anti` |
| Semantic may-race | A → B | `mayRace_mono` |
| Race freedom | B → A | `raceFree_anti` |
| Warning from the union of admitted accesses | A → B | `staticMayRace_mono` with `footprint_mono` |

`strict_effects` and `strict_races` refute the reverse implications by
removing a racing execution and keeping an ordered one on another resource.
A fixed covering summary remains sound (`covers_anti`) and gives unchanged
warnings. Comparing two separately supplied summaries requires an inclusion
premise for `staticMayRace_mono`.

`Execution.rename f` changes only resource labels. `may_rename_image` gives
the direct image of may-accesses. In `must_rename_fiber` each admitted
execution can choose a different resource mapping to the target. Semantic
races and static warnings transport forward, and `covers_rename` preserves
coverage under direct image. For injective maps the `*_rename_iff` laws
give equivalence at each image name. No surjectivity is needed.

`collision_race` turns **any** collision of two distinct names into a
racing write/read pair with a race-free source. `collision_warning` shows
the corresponding static obstruction. In `collision_must` every execution
accesses the merged name but no source name is accessed by all executions.

## Scope and checks

Indices and event types may be infinite. The examples are finite. Choosing
only finite runs or prefixes limits every quantifier to that domain. No
termination, fairness or coverage of infinite runs follows. The contract
carries no values or syntax. It supplies neither a static analyzer nor
a proof that a backend's admitted runs, resource identities, thread
identities and order realize these observations. Relabeling observations
does not establish that rerunning a renamed program produces them.

For background on event order see [Lamport (1978)][lamport]. The
[SPARC and PwT assignment comparison][comparison] uses separate observation
models. This contract identifies neither their orders nor their executions.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.WhileInstitution.Effects.Thms +Silmaril.Proofs.Logic.WhileInstitution.Effects.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.Effects.Examples
```

[defs]: ../../../Silmaril/Logic/WhileInstitution/Effects/Defs.lean
[thms]: ../../../Silmaril/Logic/WhileInstitution/Effects/Thms.lean
[examples]: ../../../Silmaril/Proofs/Logic/WhileInstitution/Effects/Examples.lean
[lamport]: https://doi.org/10.1145/359545.359563
[comparison]: pwt-sparc-assignments.md
