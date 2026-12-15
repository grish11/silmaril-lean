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
  Singleton injection is explicit so it cannot shadow a family instance.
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

For a concrete record, provide `HasConjLayoutTreeIn abi T Id` with
`⟨rfl⟩` or `⟨by decide +kernel⟩` when its declaration reduces to a
struct-only shape. This works independently of the leaf vocabulary.
An inherited x86-64 default reuses that evidence. A different default
needs `HasConjLayoutTree T Id` for the selected tree.

`conjOf T` and `conjIn abi T` preserve the whole positioned tree walk.
Converting the conjunction back to general form recovers that walk exactly.
Every declared union is rejected, including one inside a zero-length array.
Use the DNF to select an alternative explicitly.

Import [Sqlite.ABI.Layout.Normal](../../Silmaril/Formats/Sqlite/ABI/Layout/Normal.lean)
to infer both conjunction queries for SQLite atoms, aliases, public structs
and method tables. For example, use `conjOf (SqliteABI.Stable.Struct .snapshot)`.
Private structs may embed unions. A struct-only declaration such as
`SqliteABI.V35401.Backup` admits an explicit proof. Use `dnfOf` for
`SqliteABI.V35401.VdbeOp`, whose P4 member is a union.

## Verify

The [inference tests](../../Silmaril/Prelude/LayoutTree/Normal/Examples.lean)
cover both ABI queries, packing, empty and repeated arms, an unbounded family
and rejection of unions nested in a record or introduced by a custom default.

```bash
set -e
lake build --wfail +Silmaril.Prelude.LayoutTree.Normal.Axioms +Silmaril.Formats.Sqlite.ABI.Axioms
for m in Silmaril.Prelude.LayoutTree.Normal.{Shape,Thms,Family,Examples,Axioms} \
  Silmaril.Prelude.TypeFamily.Union.Defs Silmaril.Proofs.Prelude.LayoutTree.Normal.Shape \
  Silmaril.Formats.Sqlite.ABI.{Layout.Normal,Axioms}; do
  SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
```
