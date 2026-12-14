module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

/-- Successful IPC conversion reaches source EOS. Native readback preserves
the selected INT32 field and the independent slots of each footer group,
including nulls and batch boundaries. Only this position needs codec-0
flat V2 PLAIN witnesses. The wire certificate ends at exact IPC EOS. -/
theorem convert_readback_int32 {checked : Checked} {limits : Limits} {output : Arrow.ObservationLimits}
    {input : Bytes} {ordinals : Array Nat} {wire : KBytes} {position : Fin checked.width}
    {name : String} {layout : FlatColumn.Layout} {binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩}
    {expected : Fin checked.snapshot.metadata.rowGroups.length → List (Option Int32)}
    (opened : openFile limits input ordinals = .ok checked)
    (selected : checked.bindings position = .int32 name layout binding)
    (witness : ∀ j : Fin checked.snapshot.metadata.rowGroups.length,
      let group := checked.snapshot.metadata.rowGroups[j.val]
      ∃ chunk span, group.columns[binding.columnOrdinal]? = some chunk ∧
        FlatColumn.Expanded.OrderedInt32.Column limits.primitive.column.column.framing group chunk span
          .uncompressed (expected j) layout binding)
    (written : convert limits output input ordinals = .ok wire) :
    (checked.trace limits).termination = .eos ∧ ordinals[position.val]? = some binding.columnOrdinal ∧
      ∃ (stream : Arrow.MixedFlat.Timestamp.Stream) (start : Nat),
        Arrow.MixedFlat.Timestamp.read output wire = .ok stream ∧
        Arrow.MixedFlat.Timestamp.readSchema output.ipc wire = .ok (stream.fields, start) ∧
        Arrow.MixedFlat.Timestamp.BatchesWire output wire stream.fields output.ipc.batches 0 start stream.batches ∧
        stream.fields[position.val]? = some ⟨binding.leaf.name, binding.leaf.repetition == some .optional, .int32⟩ ∧
        stream.batches.length = checked.snapshot.metadata.rowGroups.length ∧
        stream.batches.map (fun b => (b.rowCount, b.columns[position.val]?)) =
          List.ofFn (fun j => (checked.snapshot.metadata.rowGroups[j.val].numRows.toNat, some (.int32 (expected j)))) := by
  obtain ⟨_, _, start, read, eos, native, header, records⟩ := convert_readback written
  cases Except.ok.inj ((readAll_opened opened).symm.trans read)
  obtain ⟨ordinal, field, count, slots⟩ := readAll_int32 opened selected witness read eos
  exact ⟨eos, ordinal, _, start, native, header, records, field, (List.length_map _).trans count, slots⟩

end Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
