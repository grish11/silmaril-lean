module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.Open.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events

/-- At EOS, a nonempty request with independent codec-0 V2 PLAIN INT32
witnesses at every position agrees with their one-batch trace on the
ordered schema, all typed nullable rows and termination. -/
theorem readAll_int32_equivalent {checked : Checked} {limits : Limits} {input : Silmaril.Formats.Bytes}
    {ordinals : Array Nat} (opened : openFile limits input ordinals = .ok checked)
    (nonempty : 0 < ordinals.size) (p : Int32Projection checked limits.primitive.column.column.framing)
    (eos : (checked.trace limits).termination = .eos) :
    Arrow.Events.EventStream.Equivalent (readAll limits input ordinals) (.ok ⟨p.schema, p.trace⟩) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.readAll_int32_equivalent
    opened nonempty p eos

/-- At a checked footer index, the group reader returns the independent
ordered batch. The first selected column also bounds the group row count. -/
theorem readGroup_int32_complete {checked : Checked} {limits : Limits}
    (p : Int32Projection checked limits.primitive.column.column.framing) (nonempty : 0 < checked.width)
    (j : Fin checked.snapshot.metadata.rowGroups.length)
    (atGroup : checked.snapshot.groupAt j.val = some checked.snapshot.metadata.rowGroups[j.val])
    (fits : p.GroupFits limits.primitive.column.column j) :
    checked.readGroup limits j.val = .ok (p.groupBatch j) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.readGroup_int32_complete
    p nonempty j atGroup fits

/-- From a successful open, the source emits one witnessed batch per
footer group and reaches EOS, including when there are no groups. -/
theorem trace_int32_complete {checked : Checked} {limits : Limits} {input : Bytes} {ordinals : Array Nat}
    (opened : openFile limits input ordinals = .ok checked) (nonempty : 0 < ordinals.size)
    (p : Int32Projection checked limits.primitive.column.column.framing)
    (fits : ∀ j, p.GroupFits limits.primitive.column.column j) :
    checked.trace limits = ⟨List.ofFn p.groupBatch, .eos⟩ :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.trace_int32_complete
    opened nonempty p fits

/-- Exact typed source events. Opening the file is the only execution premise. -/
theorem readAll_int32_complete {checked : Checked} {limits : Limits} {input : Bytes} {ordinals : Array Nat}
    (opened : openFile limits input ordinals = .ok checked) (nonempty : 0 < ordinals.size)
    (p : Int32Projection checked limits.primitive.column.column.framing)
    (fits : ∀ j, p.GroupFits limits.primitive.column.column j) :
    readAll limits input ordinals = .ok ⟨checked.schema, ⟨List.ofFn p.groupBatch, .eos⟩⟩ := by
  rw [readAll_opened opened, trace_int32_complete opened nonempty p fits]

/-- From a strictly checked snapshot, derive projection opening, every
typed group batch in footer order and EOS. -/
theorem readAll_int32_of_snapshot {checked : Checked} {limits : Limits} {input : Bytes} {ordinals : Array Nat}
    (snapshot : Snapshot.check (Failure := Unit) limits.primitive.column.snapshot input = .ok checked.snapshot)
    (flat : FlatSchema checked.snapshot.metadata.schema) (file : OpenFits limits checked ordinals)
    (nonempty : 0 < ordinals.size) (p : Int32Projection checked limits.primitive.column.column.framing)
    (fits : ∀ j, p.GroupFits limits.primitive.column.column j) :
    readAll limits input ordinals = .ok ⟨checked.schema, ⟨List.ofFn p.groupBatch, .eos⟩⟩ :=
  readAll_int32_complete (openFile_int32_complete snapshot flat file (fun i => ⟨_, _, _, p.selected i⟩))
    nonempty p fits

end Silmaril.Formats.Parquet.FlatProjection.Events
