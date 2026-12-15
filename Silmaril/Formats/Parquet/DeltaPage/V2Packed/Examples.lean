module

public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Thms
public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed.Fixture

public section

namespace Silmaril.Formats.Parquet.DeltaPage.V2Packed.Examples

open Page.HeaderWire (ChunkFrames)

/-- Zero reproduces the original chunk. Any octet in the first unused
width position leaves all six slots unchanged. -/
theorem original (tail : List UInt8) (unused : UInt8) :
    let s := source tail 1 unused
    ChunkFrames framing s ⟨4, 52⟩ [frame] ∧ FrameSlots .int64 limits .optional s frame slots ∧
    Page.readChunk framing s ⟨4, 52⟩ = .ok [frame] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 frame.value = some a ∧
      DeltaPage.decode (.signed .int64) a limits (FlatColumn.frameBody s frame) = .ok slots :=
  Proofs.Formats.Parquet.DeltaPage.V2Packed.original tail unused

/-- Width 65 in the active position preserves framing but fails INT64 decoding. -/
theorem bad_width (tail : List UInt8) :
    let s := source tail 65 0
    Page.readChunk framing s ⟨4, 52⟩ = .ok [frame] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 frame.value = some a ∧
      DeltaPage.decode (.signed .int64) a limits (FlatColumn.frameBody s frame) =
        .error (.binaryPacked .invalidWidth) :=
  Proofs.Formats.Parquet.DeltaPage.V2Packed.bad_width tail

end Silmaril.Formats.Parquet.DeltaPage.V2Packed.Examples
