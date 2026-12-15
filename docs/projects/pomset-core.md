# Labelled pomsets and finite prefixes

Import [`Silmaril.Semantics.Pomset.Core.Thms`](../../Silmaril/Semantics/Pomset/Core/Thms.lean)
for the laws or [`Silmaril.Semantics.Pomset.Core.Defs`](../../Silmaril/Semantics/Pomset/Core/Defs.lean)
for the data. The new declarations
live in `Silmaril.Semantics.Pomset`.

## Existing conventions

* [Pomset](../../Silmaril/Semantics/Pomset/Defs.lean) already bundles an arbitrary
  carrier `E : Type u`, an irreflexive transitive `lt` and `label : E → L`
  for `L : Type v`. Its `le` adds equality. The [laws](../../Silmaril/Semantics/Pomset/Thms.lean)
  use explicit label-preserving order isomorphisms, also across event universes.
* [SPARC TSO](../../Silmaril/Semantics/SparcTso/ProgramOrder/Defs.lean) specializes
  the carrier universe to zero in `TPomset`. The [program order predicate](../../Silmaril/Semantics/SparcTso/Axioms/Defs.lean)
  requires admissible labels and `FiniteHeight` (finite strict past).
  [Phased executions](../../Silmaril/Semantics/SparcTso/Phased/Defs.lean) use triples as labels.
* The [SC bridge](../../Silmaril/X86/MemoryModel/SparcTsoSC/Defs.lean)
  enumerates events by positions in a finite trace. Its label map forgets thread
  identifiers and its total order extends the pomset order. This is the
  direction of `Refinement P Q`, with the extra ordering in `Q`.

## Representation

Use `Pomset.{u} L` itself for unrestricted cardinality. `FinitePomset` and
`InfinitePomset` pair it with evidence about the carrier. Forgetting that
evidence preserves the exact event type, order and labels. Neither a numbering
nor decidability of equality or order is required.

`P.toFinite h` and `P.toInfinite h` add the corresponding proof.
`toPomset` forgets it. Both round trips are definitional equalities.
`cardinalityEquiv L` gives the classification

```lean
FinitePomset.{u} L ⊕ InfinitePomset.{u} L ≃ Pomset.{u} L
```

The inverse uses a classical case split. It does not compute a finiteness
test. Isomorphism preserves and reflects the classification even across
different event universes.

Bundling keeps event names available for positions, inclusions and witnesses.
For example, two events with the same label may be concurrent or ordered.
Quotienting by existence of an `Iso` would identify renamed representatives
but hide the particular matching of events. Clients can use `Nonempty (Iso P Q)`
when only existence matters.

An `Embedding P Q` injects occurrences, preserves labels and both preserves
and reflects order. A `Refinement P Q` bijects occurrences, preserves labels
and preserves order. It can order previously incomparable events.
`induced` restricts by event predicate, `restrict` by label set, and
`relabel` composes a function with the labelling of every occurrence.

* `Embedding.toIso` needs surjectivity. `Refinement.toIso` needs order
  reflection. The bijection in a refinement preserves and reflects carrier
  cardinality, but adding order can introduce infinitely many causes.
* `inducedEmbedding` includes a restriction in its ambient pomset.
  `Embedding.preimage` pulls back finite prefixes. Images of arbitrary
  embeddings can omit predecessors.
* Relabelling leaves the order and carrier unchanged, commutes with event
  restriction and transports all three kinds of maps. `Iso.ofRelabel`
  recovers the original label equations when the label function is injective.

## Composition

For each operation below the carrier is finite iff both carriers are finite.
The `pastFinite_*_iff` theorems give the following necessary and sufficient
conditions, including the empty carrier cases.

| Operation | When every event has finite past |
| --- | --- |
| `P.par Q` (disjoint union) | Both operands have finite past. |
| `P.concat Q` (ordinal sum) | Both have finite past and, if `Q` has any events, `P` is finite. |
| `P.seq Q` (SPARC composition) | `P` has finite past and, if `P` is finite, `Q` has finite past. |

In `concat`, each right event has every left event as a cause. In `seq`,
an infinite left carrier suppresses all right events.

## Recovery hypotheses

A `FinitePrefix P` is a finite down-closed set of events with the induced
order and labels. A prefix may have concurrent events outside it, unlike a
[sequential cut](../../Silmaril/Semantics/Pomset/Split/Defs.lean).

* `mem_finitePrefix_iff` characterizes the events visible in some prefix
  by finiteness of their strict past. `subset_finitePrefix_iff` extends this
  to sets of events. The set itself must also be finite. `FinitePrefix.generated`
  takes its downward closure to give the smallest such prefix.
* Finite prefixes are directed by union. `pastFinite_iff_cover` says they cover
  all events exactly under `PastFinite`, the existing `FiniteHeight` condition.
  Then `label_eq_iff_prefix` and `lt_iff_prefix` recover the labelled order.
  For a finite carrier, `FinitePomset.fullPrefixIso` already recovers it in one step.
* A `PrefixFamily P Q` maps each prefix into `Q` by an embedding and
  agrees on overlaps. If `P` has finite past, `glue` extends these maps
  uniquely. To check injectivity and order reflection, put both events
  in a common prefix. By `glue_surjective_iff`, joint coverage of `Q`
  is exactly the additional condition for `glueIso`.
* By `exhaustion_iff`, a nested ℕ-indexed cover exists iff `P.E` is
  countable and `P` has finite past. Take downward closures of a countable
  exhaustion by finite sets. Conversely, a countable union of finite sets
  is countable, and every covered event has finite past. `Exhaustion.cofinal`
  puts any finite set inside one stage. Stages may repeat.

The inclusion maps matter. For example, constant-labelled antichains on
ℕ and on its power set have the same finite prefix isomorphism classes,
yet their carriers have different cardinalities. These results make no
identification of arbitrary posets with a prefix completion or a coinductive type.
The same carrier and order support
[substitution by labelled pomsets](../../Silmaril/Semantics/Pomset/Substitution/Thms.lean),
[isomorphism-closed languages](../../Silmaril/Logic/Pomset/Thms.lean),
[machine executions](pomset-runs.md) and
[named PwT observations](systems/pwt-observations.md).

## Examples and checks

The [Lean examples](../../Silmaril/Proofs/Semantics/Pomset/Core/Examples.lean)
compare two concurrent occurrences of the same label with the ordered pair.
The ordered pair refines the concurrent pair and admits no isomorphism to it.
The infinite examples separate three properties of the carrier and order.
Here `LocallyFinite` means finite closed intervals and `Countable` includes
finite carriers.

| Infinite order | Countable | Locally finite | Past-finite |
| --- | --- | --- | --- |
| ℕ in stream order | Yes | Yes | Yes |
| Reverse ℕ | Yes | Yes | No |
| Discrete power set of ℕ | No | Yes | Yes |

Finite carriers have finite past, and finite past implies local finiteness.
The reverse order on ℕ has no occurrence visible in any finite prefix.

With the repository's pinned toolchain and dependencies, run

```sh
lake --wfail build +Silmaril.Semantics.Pomset.Core.Thms +Silmaril.Proofs.Semantics.Pomset.Core.Examples
```

## Reference

Kavanagh and Brookes, [*A Denotational Semantics for SPARC TSO*](https://arxiv.org/abs/1711.00931v4),
§§2.1 and 3.2.
