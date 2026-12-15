module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Thms
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Fixture

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Examples

open Page.HeaderWire

/-- Unchanged optional and required pages, with arbitrary following file bytes. -/
theorem original (tail : List UInt8) (opt : Bool) :
    let s := source tail opt .original
    let f := frame opt .original
    ChunkFrames framing s (span opt .original) [f] ∧
    FrameSlots 3 (limits opt .original) (layout opt) s f (slots opt) ∧
    Page.readChunk framing s (span opt .original) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .fixedLenByteArray a (limits opt .original) (FlatColumn.frameBody s f) =
        .ok ⟨.fixedLenBytes 3, slots opt⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.original tail opt

/-- Both originals need 12 scalar bytes. An 11-byte cap refuses either page. -/
theorem short_budget (tail : List UInt8) (opt : Bool) :
    let f := frame opt .original
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .fixedLenByteArray a { limits opt .original with scalars.bytes := 11 }
        (FlatColumn.frameBody (source tail opt .original) f) = .error (.scalar .byteLimit) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.short_budget tail opt

/-- Synthetic pages with corrected Compact sizes and the original mask still
fail on an 11-byte or 13-byte value section. -/
theorem malformed (tail : List UInt8) (opt extra : Bool) :
    let v := if extra then Variant.extra else .short
    let s := source tail opt v
    let f := frame opt v
    ChunkFrames framing s (span opt v) [f] ∧ Page.readChunk framing s (span opt v) = .ok [f] ∧
    ByteStreamSplitPage.V2Float.Sections (limits opt v).page (layout opt) s f
      ((slots opt).map Option.isSome) (raw v) ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .fixedLenByteArray a (limits opt v) (FlatColumn.frameBody s f) =
        .error (.scalar (if extra then .trailingBytes else .truncated)) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.malformed tail opt extra

/-- Unchanged all-null PyArrow page. The five definitions consume no scalar bytes. -/
theorem all_null (tail : List UInt8) :
    let s := source tail true .empty
    let f := frame true .empty
    let l := limits true .empty
    ChunkFrames framing s (span true .empty) [f] ∧
      FrameSlots 3 l .optional s f (List.replicate 5 none) ∧
      Page.readChunk framing s (span true .empty) = .ok [f] ∧
      ∃ a, FlatColumn.pageParameters .optional 0 f.value = some a ∧
        ByteStreamSplitPage.decode (leaf true) .fixedLenByteArray a l (FlatColumn.frameBody s f) =
          .ok ⟨.fixedLenBytes 3, List.replicate 5 none⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.all_null tail

/-- A synthetic required page with four slots and no value bytes still frames. -/
theorem missing_required (tail : List UInt8) :
    let s := source tail false .empty
    let f := frame false .empty
    ChunkFrames framing s (span false .empty) [f] ∧ Page.readChunk framing s (span false .empty) = .ok [f] ∧
      ∃ a, FlatColumn.pageParameters .required 0 f.value = some a ∧
        ByteStreamSplitPage.decode (leaf false) .fixedLenByteArray a (limits false .empty) (FlatColumn.frameBody s f) =
          .error (.scalar .truncated) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.missing_required tail

/-- Synthetic zero-slot frames have no definition or value bytes. -/
theorem zero_rows (tail : List UInt8) (opt : Bool) :
    let s := source tail opt .zero
    let f := frame opt .zero
    let l := limits opt .zero
    ChunkFrames framing s (span opt .zero) [f] ∧ FrameSlots 3 l (layout opt) s f [] ∧
      Page.readChunk framing s (span opt .zero) = .ok [f] ∧
      ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
        ByteStreamSplitPage.decode (leaf opt) .fixedLenByteArray a l (FlatColumn.frameBody s f) =
          .ok ⟨.fixedLenBytes 3, []⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.zero_rows tail opt

/-- Reducing the width cap fails even if there are no present values. -/
theorem short_width (tail : List UInt8) (opt : Bool) (v : Variant) :
    let f := frame opt v
    ∃ a, FlatColumn.pageParameters (layout opt) 0 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .fixedLenByteArray a { limits opt v with scalars.width := 2 }
        (FlatColumn.frameBody (source tail opt v) f) = .error (.scalar .widthLimit) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed.short_width tail opt v

/-- Synthetic leaf descriptors. Invalid lengths fail before inspecting the body. -/
theorem bad_lengths (n : Option Int) (h : n = none ∨ n = some 0 ∨ n = some (-1) ∨ n = some (2^31))
    (a : ScalarPage.Parameters) (l : Limits) (body : Bytes) :
    ByteStreamSplitPage.decode { leaf true with typeLength := n } .fixedLenByteArray a l body =
      .error .invalidFixedWidth := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Examples
