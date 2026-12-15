# Object layout without a codec

Import [Layout.Defs](../../Silmaril/Prelude/Layout/Defs.lean) for executable
geometry. `Silmaril.Layout` is the existing
[placement field](../../Silmaril/Prelude/OffsetSet/Placement/Defs.lean).
Its byte size can be zero. Its byte alignment is positive. Neither establishes
a byte encoding, a valid C declaration or a safe cast.

## Choose the query

| Input | Provider | Query |
| --- | --- | --- |
| Descriptor value | `LayoutLike α` | `LayoutLike.layout x` or `(x : Layout)` |
| Lean type | `HasLayout T` | `layoutOf T` |
| Profile and Lean type | `HasLayoutIn abi T` | `layoutIn abi T` |
| Profile and type code | `ABI.Aligned abi ι` | `ABI.field abi code` |
| Possibly incomplete type | `HasPartialLayout T` or `HasPartialLayoutIn abi T` | `partialLayoutOf T` or `partialLayoutIn abi T` |
| Possibly missing type code | `ABI.PartialLayout abi ι` | `ABI.lookupLayout abi code` |

`LayoutLike.size`, `.align` and `.alignment` project a size, a natural
alignment and an `Alignment` respectively. Values of the same descriptor type
can describe different objects. For a byte count alone, use `Size` and
`SizeLike.size`, or `HasSize T` and `HasSizeIn abi T` with `byteSizeOf` and
`byteSizeIn`. Layouts supply sizes by default. A size alone supplies no alignment.

`CLayout.HasType T` gives a low-priority `HasLayoutIn abi T` for any
`ABI.Aligned abi ScalarABI.CScalar`. Without a custom `HasLayout T`, the
default is x86-64 Linux System V, independent of the host. A custom default
also governs derived size and partial default queries. It does not supply
explicit profile instances.

```lean
import Silmaril.Prelude.Layout.Defs

open Silmaril

abbrev CLong := CLayout.Ranked .long Int64

example : (layoutOf CLong).toPair = (8, 8) := rfl
example : (layoutIn ScalarABI.Target.win64 CLong).toPair = (4, 4) := rfl
```

## Type codes and placement

A function `ι → Layout` is a total profile. `ABI.layouts abi ids` returns
ordered `List Layout` input for `OffsetSet.Placement.place`. Retain labels
with [ABI.natural](layout-abi.md). Nested C descriptions expose validated
descendants through `Ty.innerStorage`. `Record.fieldStorage` compares direct
widths and descendant layouts, allowing direct members to move. For an old
consumer that needs raw pairs, map `OffsetSet.Placement.Field.toPair` over
the descendants.

A function `ι → Layout.Result` is a partial profile.
`ABI.lookupLayouts` preserves order on success and returns the first error on
failure. A total provider lifts to success at low priority. Use `.opaque` for
a known incomplete declaration and `.unknown` for an absent ID. A pointer
can have complete geometry even when its pointee is opaque.
`Layout.ofPair` returns `.invalidAlignment` for zero alignment.
`OffsetSet.Placement.fields?` and `place?` still validate raw lists.

## Alignment and storage requirements

[Alignment](../../Silmaril/Prelude/Layout/Alignment/Thms.lean) orders
requirements by divisibility. Alignments 3 and 4 are incomparable and their
join is 12. `Alignment2.mk k` denotes `2 ^ k` bytes. `Alignment2.ofNat? n`
checks a byte count. The exponent order agrees with divisibility.
`AlignedNat.ofNat?` checks an offset, `roundUp` finds the least aligned
offset at or above it, and `weaken` preserves its value. Arithmetic is
unbounded. For array stride guarantees see the [C layout laws](formats/c-layout.md).

Import [Layout.Refinement.Thms](../../Silmaril/Prelude/Layout/Refinement/Thms.lean)
for the category of storage requirements. An arrow `a ⟶ b` exists exactly
when `b` refines `a`. Every region with enough capacity and a suitable start
for `b` then meets `a`. This determines neither field offsets nor stride.

In `Layout.Institution`, a sentence requests storage for one ID. A partial
table satisfies it if lookup succeeds and the layout refines the request.
Translating the ID forward gives the same answer as restricting the table
along the translation. The identity, composition and satisfaction laws
formalize this instance of the [Goguen–Burstall satisfaction condition](../../references.bib#L80).
The interface is independent of a general institution framework.

## Verify

The [examples](../../Silmaril/Prelude/Layout/Examples.lean) query a nested
struct and union from the [native compiler fixtures](formats/c-layout.md)
across three profiles and check a custom default and an incomplete handle.

```bash
lake build --wfail +Silmaril.Prelude.Layout.Axioms \
  +Silmaril.Prelude.ByteStruct.Axioms +Silmaril.Prelude.ByteStruct.Diagnostics
tests/formats/c-layout/check.sh
for m in Silmaril.Prelude.Layout.{Alignment.Defs,Alignment.Thms,Defs,Thms,Refinement.Defs,Refinement.Thms,Examples,Axioms} \
  Silmaril.Prelude.ByteStruct.Defs; do
  SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit 1
done
```

Kernel replay checks each named module over its compiled imports. The compiler
probe compares the fixture geometry with GCC and Clang on selected targets.
