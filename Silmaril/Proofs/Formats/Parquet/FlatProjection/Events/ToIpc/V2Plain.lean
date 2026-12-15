module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.Thms
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import all Silmaril.Formats.Parquet.FlatProjection.Defs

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

private theorem field_int32 {checked : Checked} {position : Fin checked.width}
    {name : String} {layout : FlatColumn.Layout} {binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩}
    (selected : checked.bindings position = .int32 name layout binding) :
    (fields checked.schema)[position.val]? =
      some ⟨binding.leaf.name, binding.leaf.repetition == some .optional, .int32⟩ := by
  rw [List.getElem?_eq_getElem (by simp [fields]), fields_position]
  simp [selected, Bound.field, field, binding.leafName, binding.leafRepetition]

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
  refine ⟨field_int32 selected, ?_, count.trans rows⟩
  rw [List.getElem?_eq_getElem (by rw [width]; exact position.isLt), cols position]
  exact congrArg some (bound_int32 selected atGroup atColumn witness (reads position))

theorem readAll_int32 {checked : Checked} {limits : Limits} {input : Silmaril.Formats.Bytes} {ordinals : Array Nat}
    {trace : Trace checked} {position : Fin checked.width} {name : String} {layout : FlatColumn.Layout}
    {binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩}
    {expected : Fin checked.snapshot.metadata.rowGroups.length → List (Option Int32)}
    (opened : openFile limits input ordinals = .ok checked)
    (selected : checked.bindings position = .int32 name layout binding)
    (witness : ∀ j : Fin checked.snapshot.metadata.rowGroups.length,
      let group := checked.snapshot.metadata.rowGroups[j.val]
      ∃ chunk span, group.columns[binding.columnOrdinal]? = some chunk ∧
        FlatColumn.Expanded.OrderedInt32.Column limits.primitive.column.column.framing group chunk span
          .uncompressed (expected j) layout binding)
    (read : readAll limits input ordinals = .ok ⟨checked.schema, trace⟩) (eos : trace.termination = .eos) :
    ordinals[position.val]? = some binding.columnOrdinal ∧
      (observation trace).fields[position.val]? =
        some ⟨binding.leaf.name, binding.leaf.repetition == some .optional, .int32⟩ ∧
      trace.batches.length = checked.snapshot.metadata.rowGroups.length ∧
      (observation trace).batches.map (fun b => (b.rowCount, b.columns[position.val]?)) =
        List.ofFn (fun j => (checked.snapshot.metadata.rowGroups[j.val].numRows.toNat, some (.int32 (expected j)))) := by
  rw [readAll_opened opened] at read
  cases Except.ok.inj read
  obtain ⟨snap, width, binds⟩ := openFile_exact opened
  obtain ⟨count, groups⟩ := Snapshot.check_groups snap
  have reads := trace_indexed eos
  rw [Checked.indices, count] at reads
  have len := reads.length_eq.symm.trans List.length_range
  refine ⟨?_, field_int32 selected, len, ?_⟩
  · have ordinal := (binds position).2
    rw [selected] at ordinal
    rw [Array.getElem?_eq_getElem (width ▸ position.isLt)]
    exact congrArg some ordinal.symm
  · simp only [observation, List.map_map]
    apply List.ext_getElem (by simp [len])
    intro j hj hk
    have lt : j < checked.snapshot.metadata.rowGroups.length := by simpa using hk
    obtain ⟨_, _, pos, col⟩ := witness ⟨j, lt⟩
    have atGroup := (groups j).trans (List.getElem?_eq_getElem lt)
    have run := reads.get (by simpa using lt : j < (List.range checked.snapshot.metadata.rowGroups.length).length)
      (len.symm ▸ lt)
    simp only [List.get_eq_getElem, List.getElem_range] at run
    obtain ⟨_, slots, rows⟩ := batchInput_int32 selected atGroup pos col run
    simp only [List.getElem_map, Function.comp_apply, List.getElem_ofFn, slots, rows]

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain
