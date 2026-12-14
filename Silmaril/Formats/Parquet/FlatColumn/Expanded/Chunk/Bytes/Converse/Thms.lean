module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Converse.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse

/-! Source-bound soundness of the required V2 chunk reader, given either
an independent wire chain or admission of the parsed header windows.
Neither result assumes decoder completeness.
-/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- A pre-existing wire chain fixes the framing result. Matching it
requires no additional admission of the parser's lookahead windows. -/
theorem read_sound_of_wire {t : Lossless.Table Lossless.Bytes Int} {ε : Type}
    (C : Checked t ε) {limits : ScalarPage.Limits} {framing : Page.Limits}
    {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)} {frames : List Page.Frame}
    (wire : Page.HeaderWire.ChunkFrames framing source chunk frames)
    (h : readRequiredV2Chunk C limits framing codecId source chunk numRows = .ok slots) :
    ChunkBytes t codecId framing source chunk numRows slots := by
  obtain ⟨_, _, parsed, pages, order, count⟩ :=
    Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse.read_sound_frames C h
  cases Except.ok.inj (parsed.symm.trans (Page.HeaderWire.readChunk_wire wire))
  exact ⟨_, _, wire, pages, order, count⟩

/-- A successful required V2 read on admitted header windows is source-bound. -/
theorem read_sound_bytes {t : Lossless.Table Lossless.Bytes Int} {ε : Type}
    (C : Checked t ε) {limits : ScalarPage.Limits} {framing : Page.Limits}
    {codecId : Int} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : readRequiredV2Chunk C limits framing codecId source chunk numRows = .ok slots)
    (admitted : HeadersAdmitted framing source chunk) :
    ChunkBytes t codecId framing source chunk numRows slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse.read_sound_bytes
    C h admitted

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
