module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Wire.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.Thms
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

open Arrow.MixedFlat.Timestamp.Writer (emitSchema emitRecord serialize)

variable {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing)

/-- The mixed writer emits the primitive V5 schema frame in projection
order. Its continuation envelope declares the exact metadata extent. -/
theorem emitSchema_int32 {limits : Arrow.Limits} (width : checked.width ≤ limits.fields)
    (signed : p.schemaSize < 2^31) (budget : p.schemaSize ≤ limits.metadataBytes) :
    emitSchema limits p.ipcStream.fields = .ok p.schemaFrame ∧
      p.schemaFrame.wf = true ∧ p.schemaFrame.len = 8 + p.schemaSize ∧
      Arrow.readEnvelope limits p.schemaFrame 0 = .ok (.metadata p.schemaSize) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.emitSchema_int32 p width signed budget

/-- After stream and schema admission, only the ordered record writes
remain in the serializer. The first record error retains its group index. -/
theorem serialize_int32_prefix {output : Arrow.ObservationLimits} (fits : p.PrefixFits output) :
    serialize output p.ipcStream =
      (p.ipcStream.batches.zipIdx.mapM fun (batch, index) =>
        (emitRecord output p.ipcStream.fields batch).mapError (Arrow.MixedFlat.Timestamp.Writer.Error.record index)).map
          fun (records : List KBytes) => p.schemaFrame ++ records.foldr (· ++ ·) Arrow.StreamWriter.eos :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.serialize_int32_prefix p fits

/-- The typed source batches at EOS give the independent native writer input. -/
theorem observation_int32_batches :
    observation (⟨List.ofFn p.groupBatch, .eos⟩ : Trace checked) = p.ipcStream :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.observation_int32_batches p

/-- Independent footer and selected page evidence determines the converter's
writer input, even when a later output check fails. -/
theorem convert_int32_of_wire {limits : Limits} {output : Arrow.ObservationLimits} {ordinals : Array Nat}
    (framed : Footer.Framed limits.primitive.column.snapshot.footer.maxFooterBytes
      checked.snapshot.bytes checked.snapshot.footer)
    (wire : Footer.Wire.Int32MetadataWire
      ⟨Footer.fileBytes checked.snapshot.bytes checked.snapshot.footer.start checked.snapshot.footer.stop,
        limits.primitive.column.snapshot.footer.compact, limits.primitive.column.snapshot.footer.varintMode⟩
      0 (Footer.footerLength checked.snapshot.bytes) checked.snapshot.metadata)
    (valid : Footer.FlatInt32Valid checked.snapshot.footer.start limits.primitive.column.snapshot.maxSchemaDepth
      checked.snapshot.metadata)
    (file : OpenFits limits checked ordinals) (nonempty : 0 < ordinals.size)
    (p : Int32Projection checked limits.primitive.column.column.framing)
    (fits : ∀ j, p.GroupFits limits.primitive.column.column j) :
    convert limits output checked.snapshot.bytes ordinals =
      (Arrow.MixedFlat.Timestamp.Writer.emit output p.ipcStream).mapError .writer := by
  rw [convert_eos (readAll_int32_of_wire framed wire valid file nonempty p fits) rfl,
    observation_int32_batches p]

end Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
