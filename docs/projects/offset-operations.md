# Operations on placed fields

The [unnamed interface](../../Silmaril/Prelude/OffsetSet/Operations/Thms.lean)
depends only on the [offset-set core](offset-sets.md). Import the
[labelled extension](../../Silmaril/Prelude/OffsetSet/Operations/Named/Thms.lean)
separately. Both use the namespace `Silmaril.OffsetSet.Operations`.

## Choose the operation by what must survive

| Operation | Result |
| --- | --- |
| `shift d x` | Add `d` to each start. Preserve lengths and markers. |
| `union x y` or `overlay x y` | Keep every distinct span from either input, with no precedence. |
| `inter x y` | Keep only spans present in both inputs, including shared markers. |
| `geometricInter x y` | Keep each distinct positive intersection of a pair of fields. |

These functions return a potentially infinite `Set Span`. The `Finite`
variants compute a `Sorted` value with the same members. The `Disjoint`
variants produce a `SortedDisjoint` from disjoint inputs. Structural
intersection needs only its first operand to be disjoint.

Overlay gives the union of covered bytes. For a disjoint overlay, pass
`unionDisjoint x y h` a proof of `Compatible x y`. Identical positive
rows can occur on both sides. Distinct cross-input rows must share no byte.
This condition is necessary and sufficient when both inputs are disjoint.

Structural intersection can miss shared bytes. For instance, `(1, 3)`
and `(3, 3)` differ as rows but both cover byte 3. Geometric intersection
returns `(3, 1)`. Its byte set is the intersection of the two byte sets.
It tests pairs of fields, drops empty clips and deduplicates equal clips.
It does not coalesce adjacent pieces. For compatible inputs, structural
intersection also recovers all shared bytes.

## Move a layout

Translation preserves strict lexicographic order, so `shiftFinite` maps
over the canonical list directly. Zero and composition laws hold, and
translation is injective on sets and on both normal forms. On other
carriers, `shift_eq_iff` compares interpretations. For example, a list
with duplicates still denotes the same layout as its deduplicated version.

The transport lemmas take a proof of `offsets y = shift d x` and relate
the contract on `y` at `[d + lo, d + hi)` to the contract on `x` at
`[lo, hi)`. Use `.mpr` to shift a proof forward and `.mp` to recover it.
For the set-valued shift the proof is `rfl`. For finite and disjoint
values use `offsets_shiftFinite` and `offsets_shiftDisjoint`.

`rebase? d x` returns a canonical finite layout when every start is at
least `d`, including every marker. Otherwise it returns `none`.
`rebase_spec` characterizes success by exact recovery of the original
span set under translation.

## Fill the holes in an existing layout

`gaps x lo hi h` scans the canonical fields of `x : SortedDisjoint`.
The input proof `h : Fits x lo hi` rules out reversed bounds and
out-of-bounds markers. The cursor skips empty fields wherever they occur.
Neither a marker inside an occupied field nor one inside a gap creates
a boundary. The result contains only positive runs, in order.

`covered_gaps` identifies the result with the byte complement **inside**
`[lo, hi)`. `disjoint_gaps` separates it from the original coverage.
`fillGaps` normalizes the union of original and gap rows.
`offsets_fillGaps` specifies this union exactly. By `fillGaps_sdiff`,
removing the original rows recovers exactly the added padding. Filling leaves an
already covered layout unchanged. No operation enumerates the bytes of
a field or computes alignment from a size list.

```lean
module

import Silmaril.Prelude.OffsetSet.Operations.Thms

open Silmaril OffsetSet Operations

private def fields : Sorted := ⟨[⟨4, 4⟩, ⟨5, 0⟩, ⟨10, 1⟩], by decide⟩
private def placed : SortedDisjoint := ⟨fields, by decide⟩
private theorem bounded : Fits placed 2 12 := by decide

example : (gaps placed 2 12 bounded).layout.spans =
    [⟨2, 2⟩, ⟨8, 2⟩, ⟨11, 1⟩] := by decide

private def filled := fillGaps placed 2 12 bounded

example : Fits filled 2 12 := fits_fillGaps ..
example : Partition (shiftDisjoint 100 filled) 102 112 :=
  (partition_shift_iff (offsets_shiftDisjoint 100 filled)).mpr (partition_fillGaps ..)
```

## Preserve labels and distinguish padding

`shiftNamed` and `fillGapsNamed` accept `Named.Disjoint L` for any label
type. They need no equality test on labels. Original labels, including
optional names and tags, become `some label` when filling. Only padding
has the outer label `none`. The `mem_fillGapsNamed_some` and
`mem_fillGapsNamed_none` equivalences describe both directions of this
distinction. `toDisjoint_shiftNamed` and `toDisjoint_fillGapsNamed`
prove that erasure commutes with both operations.

```lean
module

import Silmaril.Prelude.OffsetSet.Operations.Named.Thms

open Silmaril OffsetSet Operations

private def rows : List (Named.Row (Option Nat)) :=
  [(some 1, ⟨4, 4⟩), (none, ⟨5, 0⟩)]
private def placed := Named.Disjoint.ofCheck rows (by decide)
private theorem bounded : Fits placed 2 10 := by
  rw [fits_iff, placed, Named.offsets_ofCheck]
  simp [rows, Span.stop]

private def filled := fillGapsNamed placed 2 10 bounded

example : (some none, Span.mk 5 0) ∈ Named.rows filled := by
  simp [filled, placed, rows, Named.listRows]

example : Partition filled 2 10 := partition_fillGapsNamed ..
example : Fits filled 2 10 := fits_fillGapsNamed ..
```

## Verification

Use the repository's [Lean pin](../../lean-toolchain) and
[dependency pins](../../lake-manifest.json).

```sh
lake build --wfail +Silmaril.Proofs.Prelude.OffsetSet.Operations.Axioms
lake env leanchecker --fresh Silmaril.Proofs.Prelude.OffsetSet.Operations.Examples
```

The [regressions](../../Silmaril/Proofs/Prelude/OffsetSet/Operations/Examples.lean)
exercise execution and prove the boundary cases, including a single gap
of size 2⁶⁴ and an original anonymous label on an interior marker.
The [audit](../../Silmaril/Proofs/Prelude/OffsetSet/Operations/Axioms.lean)
checks operation declarations against the standard transitive axiom ceiling.
