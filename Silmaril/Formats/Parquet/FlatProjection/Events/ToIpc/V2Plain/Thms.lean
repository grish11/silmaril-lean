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

end Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
