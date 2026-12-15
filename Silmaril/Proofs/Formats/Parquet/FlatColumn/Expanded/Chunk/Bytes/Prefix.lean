module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Prefix

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open FlatColumn FlatColumn.Expanded FlatColumn.Expanded.RequiredChunk Page.HeaderWire

variable {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} {framing : Page.Limits}
  {source target : Silmaril.Formats.Bytes} {chunk : Footer.Span}

private theorem slice_eq {i j : Nat} (bound : j ≤ chunk.stop)
    (same : source.toList.take chunk.stop = target.toList.take chunk.stop) :
    sourceSlice source i j = sourceSlice target i j := by
  have through := congrArg (List.take j) same
  simp only [List.take_take, Nat.min_eq_left bound] at through
  simp only [sourceSlice, ← List.drop_take, through]

private theorem chain {start stop : Nat} {frames : List Page.Frame}
    {pages : List (List (Option Int32))}
    (same : source.toList.take chunk.stop = target.toList.take chunk.stop)
    (wire : WireChain framing source chunk start stop frames)
    (rel : List.Forall₂ (FramePage t codecId source) frames pages) :
    WireChain framing target chunk start stop frames ∧
      List.Forall₂ (FramePage t codecId target) frames pages := by
  induction wire generalizing pages with
  | nil => cases rel; exact ⟨.nil _, .nil⟩
  | @cons start stop frame rest here next ih =>
    cases rel with
    | cons page tail =>
      obtain ⟨wire', pages'⟩ := ih tail
      have within := here.within
      have endHeader : frame.header.stop ≤ chunk.stop := by
        have := within.adjacent
        have := within.payloadWidth
        have := within.chunkStop
        omega
      have body : (frameBody source frame).toList = (frameBody target frame).toList := by
        simpa only [frameBody, Footer.fileBytes, Silmaril.Formats.Bytes.toList, ByteArray.data_extract,
          Array.toList_extract, List.extract_eq_take_drop, sourceSlice] using
            slice_eq (i := frame.payload.start) within.chunkStop same
      refine ⟨.cons ⟨within, ?_, here.headerBudget⟩ wire', .cons ?_ pages'⟩
      · rw [← slice_eq endHeader same]
        exact here.headerWire
      · unfold FramePage
        rw [← body]
        exact page

theorem of_prefix_eq {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkBytes t codecId framing source chunk numRows slots)
    (same : source.toList.take chunk.stop = target.toList.take chunk.stop) :
    ChunkBytes t codecId framing target chunk numRows slots := by
  obtain ⟨frames, pages, ⟨ordered, bound, budget, wire⟩, rel, eq, count⟩ := h
  have size := congrArg List.length same
  simp only [List.length_take, Silmaril.Formats.Bytes.length_toList] at size
  obtain ⟨wire', rel'⟩ := chain same wire rel
  exact ⟨frames, pages, ⟨ordered, by omega, budget, wire'⟩, rel', eq, count⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Prefix
