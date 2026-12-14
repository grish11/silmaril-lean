module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.Thms
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Thms
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

open Silmaril.Relational

/-- A successful group read projects the independent V2 PLAIN INT32 slots
at the selected Arrow position. The original footer chunk is indexed by
the binding's column ordinal, which may differ from that position.
The field retains the source leaf's name and optionality. -/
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
      (batchInput batch).rowCount = group.numRows.toNat :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.batchInput_int32 selected atGroup atColumn witness read

/-- At EOS, the actual opened event stream retains one batch per footer
group in original order. At the requested position, each typed batch has
the footer row count and exactly the independently witnessed INT32 slots.
Only this leaf needs a codec-0 witness. -/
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
        List.ofFn (fun j => (checked.snapshot.metadata.rowGroups[j.val].numRows.toNat, some (.int32 (expected j)))) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.readAll_int32 opened selected witness read eos

end Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
