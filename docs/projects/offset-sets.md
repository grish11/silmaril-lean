# Offset sets

Use [`Silmaril.Prelude.OffsetSet.Thms`](../../Silmaril/Prelude/OffsetSet/Thms.lean)
for layout contracts and certificates. Add
[`Silmaril.Prelude.OffsetSet.Map.Thms`](../../Silmaril/Prelude/OffsetSet/Map/Thms.lean)
for finite maps. A pair is always an offset and a **size**.
[`Span`](../../Silmaril/Prelude/Span/Defs.lean) gives them the names
`start` and `length`, with exclusive end `stop`. Use `Span.pairEquiv`,
`Span.ofPair` and `Span.toPair` to convert.

## Interpreting a layout

The [carrier classes](../../Silmaril/Prelude/OffsetSet/Defs.lean) are in
`Silmaril.OffsetSet`.

- `HasOffsets α` interprets a value `x : α` as `offsets x : Set Span`.
  This can be infinite. Sets of spans and sets of pairs both have instances.
- `HasFiniteOffsets α` additionally computes `toSorted x : Sorted`. Its
  `spans` list is strictly ordered by start, then length. The class proves
  that the list and set have the same members. Lists and finsets of spans
  or pairs, sorted layouts and finite maps have instances.
- `HasDisjointOffsets α` adds disjointness for every value. Use `toDisjoint x`
  to package the sorted list and its proof as a `SortedDisjoint`.

`normalize` removes only duplicate spans. Distinct lengths at a shared
start survive, including zero. `Sorted.ext` and `SortedDisjoint.ext`
identify canonical values by equality of their span sets.
`finsetEquiv` identifies `Finset Span` with `Sorted`.

## Choosing a contract

Each predicate is a `Prop` class on the original carrier value. For example,
`Partition x lo hi` can be a theorem conclusion or an instance argument.
The `UpTo` forms fix `lo = 0`. Every bounded predicate requires `lo ≤ hi`.
At equality the byte interval is empty. Reversed bounds always fail.

| Predicate | Meaning |
| --- | --- |
| `BytesWithin` | The union `covered x` is contained in `[lo, hi)`. |
| `StartsWithin` | Starts lie in `[lo, hi]`. |
| `OffsetsWithin` | Starts lie in `[lo, hi)`. |
| `Fits` | Every span lies within the target in the sense of `Span.Within`. |
| `Covers` | Every target byte has some owner. |
| `CoversByOne` | One member covers every target byte. For an empty target, any member suffices. |
| `ExactCover` | The union of bytes equals `[lo, hi)`. |
| `Singleton` | The entire set equals `{(lo, hi - lo)}`. |
| `PairwiseDisjoint` | Distinct members share no byte. This predicate takes no bounds. |
| `Partition` | An exact cover with pairwise disjoint members. |

**Require both `Partition` and `Fits` when marker positions matter.**
A zero-width span covers no bytes and is disjoint even inside another field.
`Fits` is equivalent to `BytesWithin` together with `StartsWithin`.
A marker at `hi` fits. With `Positive x`, byte containment implies
strict offset bounds and `Fits`. Strict offset bounds alone allow overruns.

## Certifying a field list

```lean
module

import Silmaril.Prelude.OffsetSet.Thms

open Silmaril OffsetSet

private def fields : List Span := [⟨4, 8⟩, ⟨6, 0⟩, ⟨12, 4⟩, ⟨16, 0⟩]
private theorem checked : checkPartition fields 4 16 = true := by decide

example : Partition fields 4 16 := partition_of_check checked
example : Fits fields 4 16 := fits_of_check checked

private def layout := SortedDisjoint.ofCheck fields 4 16 checked
example : Partition layout 4 16 :=
  (partition_of_check checked).congr (offsets_ofCheck fields 4 16 checked).symm
```

`checkPartition` advances a cursor from `lo` to `hi` over contiguous
positive fields, skipping markers. A second pass checks all endpoints.
Neither pass enumerates bytes. This is a sufficient certificate. A raw list
with duplicated or out-of-order positive fields can fail even if its set
partitions the target. Apply `partition_of_sorted_check` and
`fits_of_sorted_check` to check the normalized list of any finite carrier.
For literal proofs, `spans_eq_of_sorted` lets the kernel verify a proposed
ordering by membership and strict order without reducing merge sort.

For sparse layouts the finite `Decidable (PairwiseDisjoint x)` instance
compares endpoints of pairs of fields. `SortedDisjoint.ofDisjoint` packages
the resulting proof. Register a carrier projection with
`HasFiniteOffsets.ofFn` or `HasDisjointOffsets.ofFn`. The predicate
`.congr` lemmas transport proofs along equal interpretations.

## Finite functions

`RightUnique` requires one size at most per start. Both equivalences
have executable inverses and preserve the interpreted span set.

- `partialMapEquiv : PartialMap ≃ Functional` uses Mathlib's `Finmap`.
  A lookup of `some 0` is a member, distinct from `none`.
- `finsuppEquiv : (Nat →₀ Nat) ≃ PositiveFunctional` reads zero as
  absence. Its graphs are exactly the right-unique layouts with positive sizes.

`mem_offsets_toFinsupp` specifies which members survive when extending a
partial function by zero.

## Verification

Use the repository's [Lean pin](../../lean-toolchain) and
[dependency pins](../../lake-manifest.json).

```sh
lake build --wfail +Silmaril.Proofs.Prelude.OffsetSet.Axioms
lake env leanchecker --fresh Silmaril.Proofs.Prelude.OffsetSet.Examples
```

The [regressions](../../Silmaril/Proofs/Prelude/OffsetSet/Examples.lean)
include counterexamples to the converse implications and a two-field
partition of more than 2⁶⁴ bytes. The
[audit](../../Silmaril/Proofs/Prelude/OffsetSet/Axioms.lean) checks
transitive axioms against the standard ceiling in [policy.toml](../../policy.toml).
