# Labelled pomsets and finite prefixes

Import `Silmaril.Semantics.Pomset.Core.Thms` for the laws or
`Silmaril.Semantics.Pomset.Core.Defs` for the data. The new declarations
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

## Recovery hypotheses

A `FinitePrefix P` is a finite down-closed set of events with the induced
order and labels. A prefix may have concurrent events outside it, unlike a
[sequential cut](../../Silmaril/Semantics/Pomset/Split/Defs.lean).

An event belongs to a finite prefix exactly when its strict past is finite.
Finite prefixes are directed by union. They recover the whole labelled
order precisely under `PastFinite`, the existing `FiniteHeight` condition.
An increasing sequence of finite prefixes covering all events additionally
requires countability. Finiteness of bounded intervals alone is insufficient.
These statements use concrete inclusions in one ambient pomset. They make no
identification of arbitrary posets with a prefix completion or a coinductive type.

## Reference

Kavanagh and Brookes, [*A Denotational Semantics for SPARC TSO*](https://arxiv.org/abs/1711.00931v4),
§§2.1 and 3.2.
