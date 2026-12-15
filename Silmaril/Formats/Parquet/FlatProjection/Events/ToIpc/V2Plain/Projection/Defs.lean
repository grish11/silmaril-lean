module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events

open Silmaril.Relational

/-- Independent V2 PLAIN INT32 evidence for every requested position.
Only the chunk lookup uses the original footer ordinal. -/
structure Int32Projection (checked : Checked) (framing : Page.Limits) where
  name : Fin checked.width → String
  layout : Fin checked.width → FlatColumn.Layout
  binding : (i : Fin checked.width) → FlatColumn.Binding checked.snapshot ⟨name i, .int32, layout i⟩
  selected : ∀ i, checked.bindings i = .int32 (name i) (layout i) (binding i)
  slots : Fin checked.width → Fin checked.snapshot.metadata.rowGroups.length → List (Option Int32)
  witness : ∀ i j,
    let group := checked.snapshot.metadata.rowGroups[j.val]
    ∃ chunk span, group.columns[(binding i).columnOrdinal]? = some chunk ∧
      FlatColumn.Expanded.OrderedInt32.Column framing group chunk span .uncompressed (slots i j) (layout i) (binding i)

namespace Int32Projection

variable {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing)

@[expose] def schema : Scan.Schema String Kind :=
  ⟨checked.width, fun i => (p.name i, .int32 ((p.layout i).repetition == .optional))⟩

theorem schema_eq : checked.schema = p.schema :=
  congrArg (PositionalSchema.mk checked.width) (funext fun i => congrArg Bound.field (p.selected i))

theorem length_slots (i : Fin checked.width) (j : Fin checked.snapshot.metadata.rowGroups.length) :
    (p.slots i j).length = checked.snapshot.metadata.rowGroups[j.val].numRows.toNat := by
  obtain ⟨_, _, _, column⟩ := p.witness i j
  exact column.facts.2.2.1

/-- One typed reference batch, in request order. The schema equality
transports the independent slots to the checked reader's cell types. -/
@[expose] def groupBatch (j : Fin checked.snapshot.metadata.rowGroups.length) : Scan.Columns checked.schema Cell :=
  p.schema_eq.symm ▸ (⟨checked.snapshot.metadata.rowGroups[j.val].numRows.toNat,
    fun i => p.slots i j, fun i => p.length_slots i j⟩ : Scan.Columns p.schema Cell)

/-- Only requested chunks must fit. Their footer ordinals and spans are
fixed by the column witnesses. -/
@[expose] def GroupFits (limits : FlatColumn.Limits) (j : Fin checked.snapshot.metadata.rowGroups.length) : Prop :=
  let group := checked.snapshot.metadata.rowGroups[j.val]
  ∀ i chunk span, group.columns[(p.binding i).columnOrdinal]? = some chunk →
    Page.columnSpan checked.snapshot.footer.start chunk.metadata = some span →
    Int32ByteArrayGroup.V2Plain.ColumnFits limits checked.snapshot.bytes group chunk span

/-- Concatenate in footer group order, counting every slot including nulls. -/
@[expose] def batch : Scan.Columns p.schema Cell where
  rowCount := (List.ofFn fun j : Fin checked.snapshot.metadata.rowGroups.length =>
    checked.snapshot.metadata.rowGroups[j.val].numRows.toNat).sum
  values i := (List.ofFn (p.slots i)).flatten
  length_eq i := by
    change ((List.ofFn (p.slots i)).flatten : List (Option Int32)).length = _
    rw [List.length_flatten, List.map_ofFn]
    exact congrArg (fun f => (List.ofFn f).sum) (funext (p.length_slots i))

/-- One aligned reference batch and EOS, independent of the reader's payload. -/
@[expose] def trace : Arrow.Events.Trace p.schema Cell Error :=
  ⟨[p.batch], .eos⟩

end Int32Projection

end Silmaril.Formats.Parquet.FlatProjection.Events
