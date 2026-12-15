module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.Thms
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Double.Fixture

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.Examples

open Page.HeaderWire

/-- Unchanged optional and required pages, with arbitrary following file bytes. -/
theorem original (tail : List UInt8) (opt : Bool) :
    let s := source tail opt .original
    let f := frame opt .original
    ChunkFrames framing s (span opt .original) [f] ∧
    FrameSlots (limits opt .original) (layout opt) s f (slots opt) ∧
    Page.readChunk framing s (span opt .original) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .double a (limits opt .original) (FlatColumn.frameBody s f) =
        .ok ⟨.doubleBits, slots opt⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Double.original tail opt

/-- Both originals need 32 scalar bytes. A 31-byte cap refuses either page. -/
theorem short_budget (tail : List UInt8) (opt : Bool) :
    let f := frame opt .original
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .double a { limits opt .original with scalars.bytes := 31 }
        (FlatColumn.frameBody (source tail opt .original) f) = .error (.scalar .byteLimit) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Double.short_budget tail opt

/-- Synthetic pages with both Compact sizes corrected still fail on lane extent. -/
theorem malformed (tail : List UInt8) (opt extra : Bool) :
    let v := if extra then Variant.extra else .short
    let s := source tail opt v
    let f := frame opt v
    ChunkFrames framing s (span opt v) [f] ∧ Page.readChunk framing s (span opt v) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .double a (limits opt v) (FlatColumn.frameBody s f) =
        .error (.scalar (if extra then .trailingBytes else .truncated)) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Double.malformed tail opt extra

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.Examples
