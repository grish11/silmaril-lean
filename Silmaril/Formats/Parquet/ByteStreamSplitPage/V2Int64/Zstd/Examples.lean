module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Thms
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Fixture

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Examples

open Page.HeaderWire
open V2Int64.Examples (layout framing leaf)

/-- Explicit true is original. The synthetic omission preserves the same ZSTD frame. -/
theorem compressed (tail : List UInt8) (opt : Bool) (flag : Option Bool)
    (on : flag.getD true = true) :
    let s := source tail opt flag
    let f := frame opt flag
    ChunkFrames framing s (span opt flag) [f] ∧
    FrameSlots codec (limits opt flag) (layout opt) s f (words opt) ∧
    Page.readChunk framing s (span opt flag) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 6 f.value = some a ∧
      decode codec (leaf opt) a (limits opt flag) (FlatColumn.frameBody s f) =
        .ok (words opt) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.compressed tail opt flag on

/-- The codec-6 writer also emits these unchanged raw, false-flag pages for less compressible inputs. -/
theorem raw (tail : List UInt8) (opt : Bool) :
    let s := V2Int64.Examples.source tail opt .original
    let f := V2Int64.Examples.frame opt .original
    let l := V2Int64.Examples.limits opt .original
    let xs := V2Int64.Examples.slots opt
    ChunkFrames framing s (V2Int64.Examples.span opt .original) [f] ∧
    FrameSlots codec l (layout opt) s f xs ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 6 f.value = some a ∧
      decode codec (leaf opt) a l (FlatColumn.frameBody s f) = .ok xs :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.raw tail opt

/-- The original five-null page has two definition bytes and an empty raw suffix. -/
theorem all_null (tail : List UInt8) :
    let s := V2Int64.Examples.source tail true .empty
    let f := V2Int64.Examples.frame true .empty
    let l := V2Int64.Examples.limits true .empty
    ChunkFrames framing s (V2Int64.Examples.span true .empty) [f] ∧
    FrameSlots codec l .optional s f (List.replicate 5 none) ∧
    ∃ a, FlatColumn.pageParameters .optional 6 f.value = some a ∧
      decode codec (leaf true) a l (FlatColumn.frameBody s f) =
        .ok (List.replicate 5 none) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.all_null tail

/-- Synthetic false with equalized sizes passes framing. Its 23 raw bytes cannot supply four words. -/
theorem false_flag (tail : List UInt8) (opt : Bool) :
    let s := source tail opt (some false)
    let f := frame opt (some false)
    ChunkFrames framing s (span opt (some false)) [f] ∧ Page.readChunk framing s (span opt (some false)) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 6 f.value = some a ∧
      decode codec (leaf opt) a (limits opt (some false)) (FlatColumn.frameBody s f) =
        .error (.scalar .truncated) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.false_flag tail opt

/-- Either original page refuses a one-byte deficit in the corresponding body cap. -/
theorem one_short (tail : List UInt8) (opt : Bool) :
    let f := frame opt (some true)
    let body := FlatColumn.frameBody (source tail opt (some true)) f
    let l := limits opt (some true)
    ∃ a, FlatColumn.pageParameters (layout opt) 6 f.value = some a ∧
      decode codec (leaf opt) a { l with page.compressedBytes := stored opt - 1 } body =
        .error (.page (.scalar (.payload .compressedLimit))) ∧
      decode codec (leaf opt) a { l with page.uncompressedBytes := output opt (some true) - 1 }
        body = .error (.page (.scalar (.payload .outputLimit))) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.one_short tail opt

/-- At exact suffix sizes, either short ZSTD-specific cap refuses the original frame. -/
theorem short_frame_caps :
    let b : Payload.Bounds := ⟨23, 23, 32, 32, 0⟩
    (FlatColumn.Zstd.decodePayload ⟨31, 1⟩ b 6 packed).toOption = none ∧
    (FlatColumn.Zstd.decodePayload ⟨32, 0⟩ b 6 packed).toOption = none :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.short_frame_caps

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Examples
