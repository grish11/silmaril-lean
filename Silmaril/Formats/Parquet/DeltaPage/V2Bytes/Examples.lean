module

public import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Thms
public import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes.Fixture

public section

namespace Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Examples

open Page.HeaderWire

/-- The original page reuses byte 0xff across a null, then yields a present empty value. -/
theorem original (tail : List UInt8) :
    let s := source tail 0
    ChunkFrames framing s ⟨4, 70⟩ [frame] ∧ FrameSlots limits .optional s frame slots ∧
    Page.readChunk framing s ⟨4, 70⟩ = .ok [frame] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 frame.value = some a ∧
      DeltaPage.decode .byteArray a limits (FlatColumn.frameBody s frame) = .ok slots :=
  Proofs.Formats.Parquet.DeltaPage.V2Bytes.original tail

/-- Read the same chunk at the bound ordinal with exact original metadata and limits. -/
theorem original_column {sn : Snapshot.Checked} (b : FlatColumn.Binding sn ⟨"b", .byteArray, .optional⟩)
    {g : Footer.RowGroup} {c : Footer.ColumnChunk} {tail : List UInt8}
    (src : sn.bytes = source tail 0) (group : sn.groupAt 0 = some g)
    (leaf : g.columns[b.columnOrdinal]? = some c) (rows : g.numRows = 5)
    (descriptor : c.metadata = metadata) (bounds : Footer.ColumnBounds sn.footer.start c) :
    FlatColumn.readColumn b columnLimits policy (decodePage limits .optional) 0 = .ok slots :=
  Proofs.Formats.Parquet.DeltaPage.V2Bytes.original_column b src group leaf rows descriptor bounds

/-- Changing byte 34 to encode prefix length one preserves framing but fails reconstruction. -/
theorem bad_first (tail : List UInt8) :
    let s := source tail 2
    Page.readChunk framing s ⟨4, 70⟩ = .ok [frame] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 frame.value = some a ∧
      DeltaPage.decode .byteArray a limits (FlatColumn.frameBody s frame) =
        .error (.byteArray .nonzeroFirstPrefix) :=
  Proofs.Formats.Parquet.DeltaPage.V2Bytes.bad_first tail

end Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Examples
