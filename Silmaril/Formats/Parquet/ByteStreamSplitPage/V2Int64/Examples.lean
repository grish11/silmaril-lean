module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Thms
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Fixture

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Examples

open Page.HeaderWire

/-- Unchanged optional and required pages, with arbitrary following file bytes. -/
theorem original (tail : List UInt8) (opt : Bool) :
    let s := source tail opt .original
    let f := frame opt .original
    ChunkFrames framing s (span opt .original) [f] ∧
    FrameSlots (limits opt .original) (layout opt) s f (slots opt) ∧
    Page.readChunk framing s (span opt .original) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a (limits opt .original) (FlatColumn.frameBody s f) =
        .ok ⟨.int64, slots opt⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.original tail opt

/-- Both originals need 32 scalar bytes. A 31-byte cap refuses either page. -/
theorem short_budget (tail : List UInt8) (opt : Bool) :
    let f := frame opt .original
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a { limits opt .original with scalars.bytes := 31 }
        (FlatColumn.frameBody (source tail opt .original) f) = .error (.scalar .byteLimit) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.short_budget tail opt

/-- Synthetic pages with both Compact sizes corrected still fail on lane extent. -/
theorem malformed (tail : List UInt8) (opt extra : Bool) :
    let v := if extra then Variant.extra else .short
    let s := source tail opt v
    let f := frame opt v
    ChunkFrames framing s (span opt v) [f] ∧ Page.readChunk framing s (span opt v) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a (limits opt v) (FlatColumn.frameBody s f) =
        .error (.scalar (if extra then .trailingBytes else .truncated)) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.malformed tail opt extra

/-- Unchanged all-null PyArrow page. The five definitions consume no scalar bytes. -/
theorem all_null (tail : List UInt8) :
    let s := source tail true .empty
    let f := frame true .empty
    let l := limits true .empty
    ChunkFrames framing s (span true .empty) [f] ∧
      FrameSlots l .optional s f (List.replicate 5 none) ∧
      Page.readChunk framing s (span true .empty) = .ok [f] ∧
      ∃ a, FlatColumn.pageParameters .optional 0 f.value = some a ∧
        ByteStreamSplitPage.decode (leaf true) .int64 a l (FlatColumn.frameBody s f) =
          .ok ⟨.int64, List.replicate 5 none⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.all_null tail

/-- A synthetic required page with four slots and no words still frames. -/
theorem missing_required (tail : List UInt8) :
    let s := source tail false .empty
    let f := frame false .empty
    ChunkFrames framing s (span false .empty) [f] ∧ Page.readChunk framing s (span false .empty) = .ok [f] ∧
      ∃ a, FlatColumn.pageParameters .required 0 f.value = some a ∧
        ByteStreamSplitPage.decode (leaf false) .int64 a (limits false .empty) (FlatColumn.frameBody s f) =
          .error (.scalar .truncated) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.missing_required tail

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Examples
