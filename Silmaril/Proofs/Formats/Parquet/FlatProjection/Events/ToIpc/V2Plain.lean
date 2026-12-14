module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.Thms
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatProjection.Events
open Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

/-- Eliminate the dependent event cell type at the selected INT32 leaf. -/
private theorem bound_int32 {snapshot : Snapshot.Checked} {limits : Limits} {index : Nat}
    {bound : Bound snapshot} {values : List (Option (Cell bound.field.2))}
    {name : String} {layout : FlatColumn.Layout} {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩}
    {group : Footer.RowGroup} {chunk : Footer.ColumnChunk} {span : Footer.Span} {expected : List (Option Int32)}
    (selected : bound = .int32 name layout binding)
    (atGroup : snapshot.groupAt index = some group) (atColumn : group.columns[binding.columnOrdinal]? = some chunk)
    (witness : FlatColumn.Expanded.OrderedInt32.Column limits.primitive.column.column.framing group chunk span
      .uncompressed expected layout binding)
    (read : bound.read limits index = .ok values) :
    column bound.field.2 values = .int32 expected := by
  subst bound
  unfold Bound.read at read
  cases run : FlatColumn.readColumn binding limits.primitive.column.column Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeInt32 limits.primitive.column layout) index with
  | error _ => simp [run, Except.mapError] at read
  | ok slots =>
    simp only [run, Except.mapError] at read
    rw [← Except.ok.inj read, Int32ByteArrayGroup.V2Plain.readColumn_eq atGroup atColumn witness run]
    rfl

theorem batchInput_int32 {checked : Checked} {limits : Limits} {index : Nat}
    {batch : Scan.Columns checked.schema Cell} {position : Fin checked.width}
    {name : String} {layout : FlatColumn.Layout} {binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩}
    {group : Footer.RowGroup} {chunk : Footer.ColumnChunk} {span : Footer.Span} {expected : List (Option Int32)}
    (selected : checked.bindings position = .int32 name layout binding)
    (atGroup : checked.snapshot.groupAt index = some group)
    (atColumn : group.columns[binding.columnOrdinal]? = some chunk)
    (witness : FlatColumn.Expanded.OrderedInt32.Column limits.primitive.column.column.framing group chunk span
      .uncompressed expected layout binding)
    (read : checked.readGroup limits index = .ok batch) :
    (fields checked.schema)[position.val]? =
        some ⟨binding.leaf.name, binding.leaf.repetition == some .optional, .int32⟩ ∧
      (batchInput batch).columns[position.val]? = some (.int32 expected) ∧
      (batchInput batch).rowCount = group.numRows.toNat := by
  obtain ⟨_, reads⟩ := readGroup_columns.mp read
  obtain ⟨_, original, rows, _⟩ := readGroup_footer read
  cases Option.some.inj (original.symm.trans atGroup)
  obtain ⟨count, width, cols⟩ := batchInput_exact batch
  refine ⟨?_, ?_, count.trans rows⟩
  · rw [List.getElem?_eq_getElem (by simp [fields]), fields_position]
    simp [selected, Bound.field, field, binding.leafName, binding.leafRepetition]
  · rw [List.getElem?_eq_getElem (by rw [width]; exact position.isLt), cols position]
    exact congrArg some (bound_int32 selected atGroup atColumn witness (reads position))

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain
