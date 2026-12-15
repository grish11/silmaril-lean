# ABI layouts for ordered type codes

A profile describes byte counts and alignment for a type code. It can be a
value carrying options, so two profiles of the same Lean type can make
different choices. The [consumer examples](../../Silmaril/Prelude/ABI/Examples.lean)
check repeated and absent names, coincident zero-width fields, internal and
terminal padding, and two distinct codes with the same layout.

See [object layout](object-layout.md) for validated layout functions, partial lookups
and default or ABI-specific queries on Lean types.

For typed getters, byte encodings and projection laws, see [typed struct layouts](struct-layout.md).

## Choose a profile

[ABI.Defs](../../Silmaril/Prelude/ABI/Defs.lean) is independent of offset sets
and Mathlib. `HasSize abi τ` supplies `size abi t`. `Aligned abi τ` extends
it with `alignment abi t` and a proof of positivity. Sizes may be zero.
Alignment one admits every byte offset. Alignment zero is invalid.

A function `τ → Nat` can itself be a size-only profile. Wrap a function
`τ → Nat × Nat` and its positivity proof in `LayoutFn τ`. The pair is
ordered by size, then alignment. The natural layout uses the size provider
inherited from `Aligned`. Register that provider once for a profile.

## Place the fields

[ABI.Placement.Defs](../../Silmaril/Prelude/ABI/Placement/Defs.lean)
provides the executable constructors without the set theory imports.
`dense` uses alignment one. `natural` uses the profile's positive
alignment. Both return a `Plan τ` retaining the list of original codes.
`denseNamed` and `naturalNamed` accept a list of name/code pairs. The
name type can be `Option ι`. The plan does not require equality on either
component or uniqueness of the names.

```lean
module

import Silmaril.Prelude.ABI.Packed.Thms

open Silmaril

private def profile : ABI.LayoutFn Nat := ⟨fun n => (n, 3), fun _ => by simp⟩
private def examplePlan := ABI.naturalNamed profile [(some "x", 1), (none, 0), (some "x", 2)]

example : examplePlan.spans = [⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 2⟩] := by decide +kernel
example : examplePlan.padding true = [⟨1, 2⟩, ⟨5, 1⟩] := by decide +kernel
example : OffsetSet.Partition (examplePlan.filledNamed true Span.length id) 0 6 :=
  examplePlan.filledNamed_partition true Span.length id
```

The Boolean `tailPad` controls rounding after the final field. Internal
alignment always applies. Tail rounding uses the least common multiple of
the requested alignments. Spans store a start and a length and denote
half-open intervals.

## Choose a view

| Expression | What it preserves |
| --- | --- |
| `p.rows` | Ordered tags and placement rows |
| `p.fieldSet` | Disjoint fields keyed by index, alignment and tag |
| `p.pieces tailPad` | Ordered fields interleaved with gaps |
| `p.paddingSet tailPad pad` | Gaps only, labelled by `pad : Span → δ` |
| `p.filledSet tailPad pad` | Fields tagged `.inl`, gaps tagged `.inr` |
| `p.filledNamed tailPad pad f` | Optional names exposed separately from the field/padding tag |
| `p.packed tailPad pad` | A new alignment-one plan with explicit fields for the gaps |

Use `fun _ => ()` for padding with no extra data. Use `id` for `f` on
optional named codes, or `fun (n, t) => (some n, t)` on mandatory names.
Padding always has name `none`. An anonymous field still has an `.inl` tag.

The [named laws](../../Silmaril/Prelude/ABI/Named/Thms.lean) identify
the plan's ordinary offsets with its field spans. Width is the span length.
Forgetting the user tag gives the placement engine's indexed set.
`lookup_iff` recovers a tagged row at its index even when multiple rows
have equal spans. The full field and filled sets determine the plan.
For optional names, `filledNamed_recover` restores the original labels and
`filledNamed_injective` recovers plan equality from equality of the named sets.
Erasing indices or mapping user tags through a lossy function can discard
information.

Filling partitions the chosen extent and retains all field offsets.
[Repacking](../../Silmaril/Prelude/ABI/Packed/Thms.lean) assigns new indices
to the interleaved fields and gaps. Original indices, alignments and tags
survive inside the field labels. `packed_rows` and `packed_relabel` remove
the new keys to recover the filled rows and set exactly. `packed_partition`
gives each byte a unique owner and `packed_fits` also bounds the positions
of empty fields. Dense placement of the original inputs removes gaps and
can move fields.

## Compare layouts

`SameSize`, `SameAlignment` and `SameLayout` compare two codes under
possibly different profiles. `PreservesSize`, `PreservesAlignment` and
`PreservesLayout` certify a translation between code types. Use `id` to
compare profiles on one code type.

The [agreement laws](../../Silmaril/Prelude/ABI/Placement/Thms.lean) lift
pointwise `List.Forall₂` proofs or a certified translation to
`Plan.SameGeometry`. This equates the ordered field parameters and hence
the spans, extent, alignment, gaps and filled spans. It leaves the original
tags distinct. Geometry alone says nothing about endianness, valid bit patterns,
value conversion, aliasing or the safety of reinterpreting storage.
For a relation on values with a common valid byte image, see [Pun](layout-pun.md).

## Checks

Run the examples and transitive axiom audit with pinned Lean. In Bash,
the [replay driver](compiler-explorer.md#kernel-replay-driver) checks each
stored module separately on top of its imports.

```sh
set -e
lake --wfail build +Silmaril.Prelude.ABI.Axioms
export LEAN_NUM_THREADS=1
driver=tools/compiler-explorer/Replay.lean
targets="Silmaril.Prelude.ABI Silmaril.Proofs.Prelude.ABI"
modules=$(SILMARIL_REPLAY_TARGETS="$targets" lake env lean "$driver")
lake env xargs -P4 -I% env SILMARIL_REPLAY_MODULE=% lean "$driver" <<<"$modules"
```
