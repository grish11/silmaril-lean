# WHILE comparisons and name queries

Import [Enriched.Thms](../../../Silmaril/Logic/WhileInstitution/Enriched/Thms.lean)
and open `Silmaril.Logic.WhileInstitution.Enriched`.
For a category of signatures, supply functors `P` for programs and `N` for
names, and a fixed observation type `O`. The [definitions](../../../Silmaril/Logic/WhileInstitution/Enriched/Defs.lean)
give a plain presentation `plain P N O` and its institution `inst P N O`
with discrete model categories.

## Questions at one signature

| Sentence | Meaning in model `M` |
| --- | --- |
| `.compare (.eq p q)` | The outcome sets of `p` and `q` are equal. |
| `.compare (.le p q)` | Every outcome of `p` is an outcome of `q`. |
| `.all p k xs` | Every name in `xs` belongs to `M.names p k`. |
| `.disjoint p k xs` | No name in `xs` belongs to `M.names p k`. |

`holds_singleton` gives membership with `xs = {x}`. Sets can be infinite.
The property tags distinguish occurrence, syntactic read or write, a static
parallel warning, may or must read or write, and may-race. Abstract models
assign sets freely to these tags. Even two programs with equal outcome sets
can have different name sets.

## Changing signatures

For a signature arrow, write `f` and `g` for its program and name maps.
`Sentence.map` sends `p` to `f p` and `xs` to its direct image under `g`.
`Model.pull` uses the target outcomes of `f p` and takes the inverse image
of each target name set. `holds_map` proves satisfaction in both directions,
including when names collide. For a separately chosen source model, `pull_eq`
asks for outcome equality and membership agreement at each mapped name.
`holds_map_of_pull_eq` then transports every sentence.

Extra target names are invisible to the reduct. For example, if a target
write set contains both the renamed `x` and a fresh name, the source write
set may be exactly `{x}`. Claiming that the target writes *only* the renamed
`x` would be unsound. Neither probe makes that claim.

`comparisons` includes the [comparison institution](while-institution.md)
by wrapping sentences and forgetting the name sets of models.
`comparisons_modelExpansive` extends any outcome assignment by empty name
sets. Consequently `comparisons_faithful` reflects semantic consequence for
arbitrary comparison premises. This result quantifies over all assignments.
It gives no realization or adequacy theorem for a language implementation.

## Models of admitted runs

Import [Enriched.Executions.Thms](../../../Silmaril/Logic/WhileInstitution/Enriched/Executions/Thms.lean).
The [adapter](../../../Silmaril/Logic/WhileInstitution/Enriched/Executions/Defs.lean)
takes a set of `Run T N O` records per program. Each run pairs an
[access execution](while-effects.md) with a set of outcomes. Comparisons
observe the union of these sets. A run contributing no outcome still counts
for access and race questions.

`seqModel extra runs` and `parModel extra runs` use the shared WHILE
[syntax summaries](while-support.md). The caller supplies the read and write
occurrences of each extension leaf. Use `Empty.elim` without extensions.

| Tag | Membership of a name in these models |
| --- | --- |
| `.occurs` | The name occurs as a syntactic read or write. |
| `.syntactic k` | The summary lists the name for kind `k`. Guards and right-hand sides contribute reads, assignment targets contribute writes. |
| `.warning` | At some explicit parallel node, both branches mention the name and at least one writes it. |
| `.may k` | Some admitted run has an event of kind `k` on the name. |
| `.must k` | Every admitted run has such an event. The witness can vary by run. |
| `.mayRace` | In one admitted run, two events on the name belong to different threads, are unordered in both directions, and at least one writes. |

`occurs_eq` proves that the occurrence set is the union of the two
syntactic access sets. An arbitrary abstract assignment can violate this law.

The structural lists are finite. They include both arms of a conditional
and visit a loop guard and body once. They do not count dynamic iterations.
The set of runs and the event type of each execution may be infinite.
Which finite, infinite, terminating or diverging executions contribute is
up to the caller. The adapter makes no completeness or fairness claim.

With no admitted runs, may-access and may-race are empty and must-access
holds at every name. `all_may_of_all_must` needs a nonempty run set.
`disjoint_mayRace_of_disjoint_warning` requires `CoversConcurrent` for
every admitted run. Each concurrent pair on the same resource must be
accounted for on opposite sides of a recorded fork. A syntactic warning
alone supplies no execution witness.

## Transport of chosen models

`ofRuns_pull` proves equality with the source model when the name map is
injective, the summary is mapped structurally, and the admitted target
records for each translated program are exactly the image of the source
records under `Run.rename`. Renaming preserves the event type, threads,
kinds, order and outcomes. This is a sufficient condition. If a backend
reindexes events or changes its representation, it can instead establish
the observation-level conditions of `pull_eq`.

`seqModel_reduct` and `parModel_reduct` specialize this result to the
[program functors](while-signatures.md). They derive structural transport
from the extension leaves' occurrence lists commuting with the signature
map. The caller still proves injectivity on names and the run-image law.
Merging names can introduce a conflict. Adding runs can introduce a race
or invalidate a must-access. These obligations are separate from proving
that the runs adequately describe a particular execution semantics.
Different backends can give different answers, as illustrated by the
[SPARC and PwT assignment comparison](pwt-sparc-assignments.md).

## Worked signature extension

The [checked example](../../../Silmaril/Proofs/Logic/WhileInstitution/Enriched/Executions/Example.lean)
uses `Signatures.parallelPrograms` with identifiers varying over types,
`UInt8` values and no extension leaves. It admits one two-event run for
a fork of two literal assignments and no runs for other syntax. The events
are unordered writes by distinct threads. The observation is the byte
pair in left/right branch order. It carries no final store.

| Program | Observed pair | Must-write names | Warning and may-race names |
| --- | --- | --- | --- |
| `false := 7 ∥ false := 9` | `(7, 9)` | `{false}` | `{false}` |
| `false := 7 ∥ true := 9` | `(7, 9)` | `{false, true}` | `∅` |

`runs_map` proves the run-image law for this fragment. `reduct_extend`
and `transport` apply it to `some : Bool → Option Bool`, leaving `none`
fresh. `transported_comparison_and_races` proves that the byte comparison
and contrasting race answers survive the extension. The translated
disjointness test ranges over `some '' Set.univ`, which excludes `none`.
`fork_warning_iff_race` is specific to the two unordered writes.
The example defines its own observations and proves no backend equivalence.

## Check

```sh
lake build --wfail +Silmaril.Logic.WhileInstitution.Enriched.Thms \
  +Silmaril.Proofs.Logic.WhileInstitution.Enriched.Executions.Example
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.Enriched.Executions.Example
```
