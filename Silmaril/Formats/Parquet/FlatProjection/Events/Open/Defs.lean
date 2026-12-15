module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Defs

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events

/-- The flat binder inspects every leaf. Distinct names make its name search
agree with the original ordinal, even for a reordered or repeated request. -/
@[expose] def FlatSchema (schema : List Footer.SchemaElement) : Prop :=
  ∃ root leaves, schema = root :: leaves ∧ root.numChildren = some (leaves.length : Int) ∧
    (leaves.map (·.name)).Nodup ∧ ∀ leaf ∈ leaves, leaf.physicalType.isSome ∧
      leaf.numChildren.getD 0 = 0 ∧ (leaf.repetition = some .required ∨ leaf.repetition = some .optional)

/-- Source limits and the correspondence between each requested position
and the original footer ordinal. -/
structure OpenFits (limits : Limits) (checked : Checked) (ordinals : Array Nat) : Prop where
  bytes : checked.snapshot.bytes.length ≤ limits.primitive.column.maxFileBytes
  fields : ordinals.size ≤ limits.primitive.maxFields
  rows : checked.snapshot.metadata.numRows.toNat ≤ limits.primitive.maxFileRows
  groups : checked.snapshot.metadata.rowGroups.length ≤ limits.maxGroups
  width : checked.width = ordinals.size
  order : ∀ i : Fin checked.width, (checked.bindings i).ordinal = ordinals[i.cast width]

end Silmaril.Formats.Parquet.FlatProjection.Events
