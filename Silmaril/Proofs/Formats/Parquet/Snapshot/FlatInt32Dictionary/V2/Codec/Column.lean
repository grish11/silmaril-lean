module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Defs
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Source.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Thms
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Codec
open DictionaryChunk.V2.Snappy.Scanner (Budget)

variable {l : Limits} {cap : Budget} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {c : Footer.ColumnChunk} {m : Footer.ColumnMetadata} {chunk : Chunk}

private theorem zero {u : V2.Mixed.Chunk} (w : u.Wire l s start field rows m) : m.codec = 0 := by
  cases u with
  | plain _ _ => exact w.codec
  | dictionary _ _ _ => exact w.first.codec

public theorem frames (w : chunk.Wire l s start field rows m) :
    m.codec = chunk.codec ∧ m.dictionaryPageOffset = chunk.dictionaryOffset ∧
    m.dataPageOffset = (chunk.dataStart : Int) ∧ Page.columnSpan start m = some chunk.span ∧
    Page.readChunk (V2.Mixed.Layout.framing l m) s chunk.span = .ok chunk.frames ∧
    chunk.slots.length = rows := by
  cases chunk with
  | uncompressed u =>
    obtain ⟨mode, offset, loc, read, total⟩ := V2.Mixed.Chunk.Wire.frames w
    refine ⟨zero w, mode, offset, loc, ?_, total⟩
    unfold V2.Mixed.Layout.framing
    rw [mode]
    cases u <;> exact read
  | snappy pos d bs =>
    obtain ⟨wire, _⟩ := w
    refine ⟨wire.codec, wire.leading, wire.firstData, wire.framed.1, ?_, wire.total⟩
    unfold V2.Mixed.Layout.framing
    rw [wire.leading]
    exact wire.framed.2.1

public theorem read (i : Nat) (w : chunk.Wire l s start field rows c.metadata)
    (budget : WithinBudget cap c.metadata) :
    ∃ v, readColumn l cap s start rows i field c = .ok v ∧ v.cells.toList = chunk.slots := by
  cases chunk with
  | uncompressed u =>
    obtain ⟨v, scanned, eq⟩ := V2.Mixed.readColumn_wire w
    exact ⟨v, by simp [readColumn, zero w, scanned, Except.mapError], eq⟩
  | snappy pos d bs =>
    obtain ⟨wire, decl⟩ := w
    obtain ⟨stored, expanded⟩ := budget wire.codec
    rw [wire.sizes.2.2] at stored
    rw [decl.2.2] at expanded
    have scanned := DictionaryChunk.V2.Snappy.Scanner.scanColumn_wire (cap := cap) wire decl (by omega) (by omega)
    let slots := bs.flatMap DictionaryChunk.V2.Snappy.Data.slots
    have count : slots.length = rows := wire.total
    refine ⟨⟨slots.toArray, by simp [count]⟩, ?_, by simp [Chunk.slots, slots]⟩
    simp [readColumn, wire.codec, wire.leading, scanned, Except.mapError, Bind.bind, Except.bind, slots, wire.total]

-- Only the codec-0 branch needs an additional comparison with its original frames.
public theorem declared (w : chunk.Wire l s start field rows m) :
    (∀ u : V2.Mixed.Chunk, u.Wire l s start field rows m → V2.Mixed.Layout.Declared field.layout rows u m) ↔
      V2.Layout.Accounted m chunk.frames := by
  cases chunk with
  | uncompressed u =>
    exact ⟨fun h => (V2.Mixed.Layout.declared_iff w).mp (h u w),
      fun h => V2.Mixed.Layout.declared_of_wire w ((V2.Mixed.Layout.declared_iff w).mpr h)⟩
  | snappy pos d bs =>
    obtain ⟨wire, decl⟩ := w
    exact ⟨fun _ => wire.declared_iff.mp decl, fun _ _ raw => by
      have := zero raw
      have := wire.codec
      omega⟩

public theorem unsupported (i : Nat) (h0 : c.metadata.codec ≠ 0) (h1 : c.metadata.codec ≠ 1) :
    readColumn l cap s start rows i field c = .error (.source (.column i field.name (.codec c.metadata.codec))) := by
  simp [readColumn, h0, h1]

public theorem missing (i : Nat) (snappy : c.metadata.codec = 1) (absent : c.metadata.dictionaryPageOffset = none) :
    readColumn l cap s start rows i field c = .error (.column i field.name (.column .missingDictionary)) := by
  simp [readColumn, snappy, absent]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec
