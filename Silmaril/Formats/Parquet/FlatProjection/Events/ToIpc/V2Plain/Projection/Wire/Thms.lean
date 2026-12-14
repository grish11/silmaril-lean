module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Thms
public import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Wire

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events

/-- From plaintext file bytes to one ordered typed batch per footer group and EOS.
The reference snapshot supplies bytes, a span and metadata. The reader builds
its own group index. Only requested columns need codec-0 V2 PLAIN pages. -/
theorem readAll_int32_of_wire {checked : Checked} {limits : Limits} {ordinals : Array Nat}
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
    readAll limits checked.snapshot.bytes ordinals = .ok ⟨checked.schema, ⟨List.ofFn p.groupBatch, .eos⟩⟩ :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Wire.readAll_int32_of_wire
    framed wire valid file nonempty p fits

end Silmaril.Formats.Parquet.FlatProjection.Events
