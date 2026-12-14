module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Thms
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Prefix
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique

/-! Laws of byte-bound required V2 column chunks.

The source-bound relation reads back to the frame chain selected by the wire
reader, and forgets header bytes to the existing span-bound chunk relation.
With the default codec table and uncompressed pages it determines the ordered slots.
No decoder completeness theorem is stated: required decoding is sound only.
-/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- Replacing bytes after the chunk preserves its independent witness.
Footer selection on the new source must still be established separately. -/
theorem ChunkBytes.of_prefix_eq {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {framing : Page.Limits} {source target : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkBytes t codecId framing source chunk numRows slots)
    (same : source.toList.take chunk.stop = target.toList.take chunk.stop) :
    ChunkBytes t codecId framing target chunk numRows slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Prefix.of_prefix_eq h same

/-- Byte-bound frames are exactly the frames returned by `Page.readChunk`. -/
theorem ChunkBytes.framed {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {framing : Page.Limits} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkBytes t codecId framing source chunk numRows slots) :
    ∃ (frames : List Page.Frame) (pages : List (List (Option Int32))),
      Page.readChunk framing source chunk = .ok frames ∧
      List.Forall₂ (FramePage t codecId source) frames pages ∧
      slots = pages.flatten ∧ slots.length = numRows := by
  obtain ⟨frames, pages, framed, rel, hslots, hlen⟩ := h
  exact ⟨frames, pages, Page.HeaderWire.readChunk_wire framed, rel, hslots, hlen⟩

/-- Forgetting serialized headers yields the existing required chunk relation. -/
theorem ChunkBytes.toChunk {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {framing : Page.Limits} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkBytes t codecId framing source chunk numRows slots) :
    RequiredV2ChunkWith t codecId source chunk numRows slots := by
  obtain ⟨frames, pages, framed, rel, hslots, hlen⟩ := h
  refine ⟨frames, pages, framed.1, framed.2.1, framed.2.2.2.toChain, rel, hslots, hlen⟩

/-- With the default table, V2 PLAIN pages marked uncompressed determine a
unique list of slots in wire order, whatever the column's codec ID. -/
theorem ChunkBytes.unique_uncompressed {codecId : Int} {framing : Page.Limits}
    {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {xs ys : List (Option Int32)}
    (h : ChunkBytes table codecId framing source chunk numRows xs)
    (k : ChunkBytes table codecId framing source chunk numRows ys)
    (raw : UncompressedPages framing source chunk) : xs = ys :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique.unique_uncompressed h k raw

/-- Raw pages use identity regardless of the declared codec. This transports
only byte evidence, never the codec equality demanded by a footer binding. -/
theorem ChunkBytes.change_codec_of_raw {codecId other : Int} {framing : Page.Limits}
    {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkBytes table codecId framing source chunk numRows slots)
    (raw : UncompressedPages framing source chunk) :
    ChunkBytes table other framing source chunk numRows slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique.change_codec_of_raw h raw

/-- With the default table, lawfulness for both effective V2 codecs
suffices for any sequence of compressed and raw pages. -/
theorem ChunkBytes.unique_of_lawful {codecId : Int} {framing : Page.Limits}
    {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {xs ys : List (Option Int32)}
    (h : ChunkBytes table codecId framing source chunk numRows xs)
    (k : ChunkBytes table codecId framing source chunk numRows ys)
    (law : ∀ flag, (table.interpret (ScalarPage.v2Codec codecId (some flag))).Lawful) : xs = ys :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique.unique_of_lawful h k law

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
