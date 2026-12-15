# Bounded layout families and tree projections

Open `Silmaril`. These opt-in modules use geometry alone.

## Families

Import [TypeFamily.Union.Defs](../../Silmaril/Prelude/TypeFamily/Union/Defs.lean).
`UnionLike F T` exposes an index type, the original arm of type `T` at
each index, and a common storage bound. All arms start at offset zero.

* `LayoutFamily.singleton x` works for any `LayoutLike` carrier and preserves
  its exact layout, even if the size is not a multiple of the alignment.
  `StructLike` abbreviates [`BoundedOffsets`](located-layout.md).
  `UnionLike.spans_fit` bounds every selected span, including empty markers.
  Injection is explicit by default. Use `open scoped Silmaril.UnionLike.Singleton`
  for a low-priority `UnionLike T T` instance on bounded finite span carriers.
  Then `UnionLike.arm x ()` returns `x` with its original geometry and
  `packed = false`. Existing family and tree projections take precedence.
  A singleton index is inhabited even for an empty span set. General unions
  may have no index, and geometry supplies no inhabitant of a decoded type.
* `LayoutFamily.ofList xs` and `ofFin arms` use C union placement with
  tail padding. For a [type family](type-families.md) use `ofFin F.layouts`
  on finite indices, or `ofFin (F.layoutsIn abi ∘ codes.get)` for an ordered
  list of codes. Repeated codes retain separate indices.
* For an arbitrary index type, construct `LayoutFamily I T` with the layout,
  packing flag, arm function and proof of `Layout.Refines` at every index.
  An unbounded family need not admit such a layout. No minimality is required.

The root width covers each original arm. In natural placement every arm
alignment divides the root alignment. With `packed := true`, the effective
alignment is one. An arm still reports its intrinsic geometry. This bound
makes no promise that a packed address is suitable for a native load.

## Tree projections

Import [LayoutTree.Normal.Thms](../../Silmaril/Prelude/LayoutTree/Normal/Thms.lean).
`HasDNFLayoutTree` and `HasDNFLayoutTreeIn` reuse the total tree classes.
`dnfOf T` and `dnfIn abi T` give the existing lazy [indexed alternatives](layout-trees.md).
Import `Silmaril.Prelude.LayoutTree.Normal.Family` to use these as
`UnionLike` families. Each selected flat struct retains the full root layout.

For concrete `@[c_struct]` records the generator checks the selected
default and the ABI-generic tree when processing the declaration. It
registers kernel-checked evidence for shapes that reduce to true, including
nested records. Instance search reuses these proofs. Built-in C scalar
leaves and ranked leaves also have evidence.

A custom provider or a field of unknown shape can require explicit
`HasConjLayoutTreeIn abi T Id` evidence. The inherited x86-64 default
can reuse that proof. A different default needs evidence for its own tree.
For a concrete product the proof can be as short as `⟨rfl⟩`.

`conjOf T` and `conjIn abi T` preserve the whole positioned tree walk.
Converting the conjunction back to general form recovers that walk exactly.
Every declared union is rejected, including one inside a zero-length array.
Use the DNF to select an alternative explicitly.

Import [Sqlite.ABI.Layout.Normal](../../Silmaril/Formats/Sqlite/ABI/Layout/Normal.lean)
to infer both conjunction queries for SQLite atoms, aliases, public structs
and method tables. For example, use `conjOf (SqliteABI.Stable.Struct .snapshot)`.
Product-only private records, including both versioned backup layouts,
also have instances. Use `dnfOf` for `SqliteABI.V35401.VdbeOp`, whose P4
member is a union. Import [ExtensionABI.Normal](../../Silmaril/Formats/Sqlite/ExtensionABI/Normal.lean)
for an extension slot or a complete API table. Its proof covers arbitrary
tables and ABI profiles. The opaque public handle stays incomplete.

## Verify

The [inference tests](../../Silmaril/Prelude/LayoutTree/Normal/Examples.lean)
cover both ABI queries, packing, empty and repeated arms, an unbounded family
and rejection of unions nested in a record or introduced by a custom default.

```bash
set -e
lake build --wfail +Silmaril.Prelude.LayoutTree.Normal.Axioms +Silmaril.Formats.Sqlite.ABI.Axioms \
  +Silmaril.Formats.Sqlite.ExtensionABI.Axioms +Silmaril.Prelude.ByteStruct.Axioms +Silmaril.Prelude.ByteStruct.Diagnostics
for m in Silmaril.Prelude.LayoutTree.Normal.{Evidence,Shape,Thms,Family,Examples,Axioms} \
  Silmaril.Prelude.TypeFamily.Union.Defs Silmaril.Proofs.Prelude.LayoutTree.Normal.Shape \
  Silmaril.Prelude.ByteStruct.{Thms,Derive} Silmaril.Formats.Sqlite.ABI.{Layout.Normal,Axioms} \
  Silmaril.Formats.Sqlite.ExtensionABI.{Normal,Axioms}; do
  SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
```
