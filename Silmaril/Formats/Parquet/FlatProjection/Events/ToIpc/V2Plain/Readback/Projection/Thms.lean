module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection.Defs
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

variable {checked : Checked} {limits : Limits} {output : Arrow.ObservationLimits}
  {input : Bytes} {ordinals : Array Nat}

/-- After source EOS, conversion is exactly the checked writer applied to
the independent group batches. Writer admission is still required. -/
theorem convert_int32_eos (opened : openFile limits input ordinals = .ok checked)
    (nonempty : 0 < ordinals.size) (p : Int32Projection checked limits.primitive.column.column.framing)
    (eos : (checked.trace limits).termination = .eos) :
    convert limits output input ordinals =
      (Arrow.MixedFlat.Timestamp.Writer.emit output p.ipcStream).mapError .writer :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection.convert_int32_eos
    opened nonempty p eos

/-- For a nonempty request witnessed at every position and group, successful
conversion reaches source EOS. Native IPC readback recovers exactly the
independent ordered fields and group batches through the final EOS marker. -/
theorem convert_readback_int32_projection {wire : KBytes} (opened : openFile limits input ordinals = .ok checked)
    (nonempty : 0 < ordinals.size) (p : Int32Projection checked limits.primitive.column.column.framing)
    (written : convert limits output input ordinals = .ok wire) :
    (checked.trace limits).termination = .eos ∧
      Arrow.MixedFlat.Timestamp.read output wire = .ok p.ipcStream ∧
      ∃ start, Arrow.MixedFlat.Timestamp.readSchema output.ipc wire = .ok (p.ipcStream.fields, start) ∧
        Arrow.MixedFlat.Timestamp.BatchesWire output wire p.ipcStream.fields output.ipc.batches 0 start
          p.ipcStream.batches :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection.convert_readback_int32_projection
    opened nonempty p written

end Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
