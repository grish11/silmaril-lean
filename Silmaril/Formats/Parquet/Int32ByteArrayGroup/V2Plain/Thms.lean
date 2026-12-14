module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Defs
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain

/-! Agreement of the Arrow INT32 page callback with independent V2 PLAIN
witnesses. The column codec is UNCOMPRESSED. Either V2 flag is allowed. -/

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

variable {limits : Limits} {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement}
  {metadata : Footer.ColumnMetadata} {source : Bytes} {frame : Page.Frame}
  {observed expected : List (Option Int32)}

/-- Successful decoding preserves the exact validity mask and signed PLAIN
values in wire order. The caller supplies the same layout as the witness. -/
theorem decodeInt32_projections (codec : metadata.codec = 0)
    (witness : FrameSlots layout metadata.codec source frame expected)
    (read : decodeInt32 limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok observed) :
    observed.map Option.isSome = expected.map Option.isSome ∧ observed.filterMap id = expected.filterMap id :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.projections codec witness read

/-- Both lists reconstruct from the same mask and values, including every
optional null position. Required witnesses have only present slots. -/
theorem decodeInt32_eq (codec : metadata.codec = 0)
    (witness : FrameSlots layout metadata.codec source frame expected)
    (read : decodeInt32 limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok observed) :
    observed = expected := by
  have actual := FlatPage.reconstruct_ok_iff.mpr (decodeInt32_projections codec witness read)
  have specified := FlatPage.reconstruct_ok_iff (slots := expected) |>.mpr ⟨rfl, rfl⟩
  exact Except.ok.inj (actual.symm.trans specified)

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain
