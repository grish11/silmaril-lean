module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.Thms
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.Fixture

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.Examples

open Page.HeaderWire
open V2Int64.Examples (layout framing leaf)

/-- Explicit true is the original PyArrow spelling. Omission is a synthetic Compact header with the same block. -/
theorem compressed (tail : List UInt8) (opt : Bool) (flag : Option Bool)
    (on : flag.getD true = true) :
    let s := source tail opt flag
    let f := frame opt flag
    ChunkFrames framing s (span opt flag) [f] ∧
    FrameSlots (limits opt flag) (layout opt) s f (words opt) ∧
    Page.readChunk framing s (span opt flag) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 1 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a (limits opt flag) (FlatColumn.frameBody s f) =
        .ok ⟨.int64, words opt⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.compressed tail opt flag on

/-- The codec-1 writer also emits these unchanged raw, false-flag pages for less compressible inputs. -/
theorem raw (tail : List UInt8) (opt : Bool) :
    let s := V2Int64.Examples.source tail opt .original
    let f := V2Int64.Examples.frame opt .original
    let l := V2Int64.Examples.limits opt .original
    let xs := V2Int64.Examples.slots opt
    ChunkFrames framing s (V2Int64.Examples.span opt .original) [f] ∧
    FrameSlots l (layout opt) s f xs ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 1 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.raw tail opt

/-- The original five-null page has two definition bytes and an empty raw suffix. -/
theorem all_null (tail : List UInt8) :
    let s := V2Int64.Examples.source tail true .empty
    let f := V2Int64.Examples.frame true .empty
    let l := V2Int64.Examples.limits true .empty
    ChunkFrames framing s (V2Int64.Examples.span true .empty) [f] ∧
    FrameSlots l .optional s f (List.replicate 5 none) ∧
    ∃ a, FlatColumn.pageParameters .optional 1 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf true) .int64 a l (FlatColumn.frameBody s f) =
        .ok ⟨.int64, List.replicate 5 none⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.all_null tail

/-- Synthetic false with equalized sizes passes framing. Its 14 raw bytes cannot supply four words. -/
theorem false_flag (tail : List UInt8) (opt : Bool) :
    let s := source tail opt (some false)
    let f := frame opt (some false)
    ChunkFrames framing s (span opt (some false)) [f] ∧ Page.readChunk framing s (span opt (some false)) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 1 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a (limits opt (some false)) (FlatColumn.frameBody s f) =
        .error (.scalar .truncated) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.false_flag tail opt

/-- Either original page refuses a one-byte deficit in the corresponding body cap. -/
theorem one_short (tail : List UInt8) (opt : Bool) :
    let f := frame opt (some true)
    let body := FlatColumn.frameBody (source tail opt (some true)) f
    let l := limits opt (some true)
    ∃ a, FlatColumn.pageParameters (layout opt) 1 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a { l with page.compressedBytes := stored opt - 1 } body =
        .error (.page (.payload .compressedLimit)) ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a { l with page.uncompressedBytes := output opt (some true) - 1 }
        body = .error (.page (.payload .outputLimit)) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.one_short tail opt

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.Examples
