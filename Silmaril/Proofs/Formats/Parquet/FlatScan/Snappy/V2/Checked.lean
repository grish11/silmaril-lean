module

public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
import all Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Checked.Defs
import Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2.Read
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Chunk.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Page.Thms

namespace Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2

open Silmaril.Formats Silmaril.Formats.Parquet
open FlatScan.Snappy.V2
open DictionaryChunk.V2.Snappy (Data)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes chain_storedSize)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted Advertises)

variable {l : FlatScan.Limits} {pages : ScalarPage.Limits} {s : Bytes} {footerStart rows : Nat} {field : FlatScan.Field}
  {span : Footer.Span} {bs : List Data} {m : Footer.ColumnMetadata} {c : Footer.ColumnChunk}
  {maxStored maxExpanded : Nat} {v : FlatScan.ColumnValues rows}

private theorem first {fs : List Page.Frame} {a z : Nat}
    (chain : Page.Chain span a z fs) (pos : a < z) :
    fs.head?.map (fun f => (f.header.start : Int)) = some (a : Int) := by
  cases chain with
  | nil => omega
  | cons here _ => simp [here.headerStart]

public theorem framed (w : ColumnWire l pages s footerStart field rows m span bs) :
    Page.columnSpan footerStart m = some span ∧ Page.readChunk l.page s span = .ok (bs.map Data.frame) ∧
      (bs.map Data.frame).head?.map (fun f => (f.header.start : Int)) = some m.dataPageOffset := by
  have read := Page.HeaderWire.readChunk_wire w.frames
  exact ⟨located w, read, w.firstData.symm ▸ first (Page.readChunk_chain read).2.2 w.positive⟩

private theorem totals (wire : ∀ b ∈ bs, PlainPage l pages s field.layout b) :
    storedChunkBytes (bs.map Data.frame) = storedBytes bs ∧
      rawChunkBytes (bs.map Data.frame) = expandedBytes bs := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨stored, expanded⟩ := ih (fun p h => wire p (.tail _ h))
    unfold storedChunkBytes rawChunkBytes storedBytes expandedBytes at *
    simp only [List.map_cons, List.sum_cons, (wire b (.head _)).wire.header, stored, expanded, and_self]

public theorem sizes (w : ColumnWire l pages s footerStart field rows m span bs) :
    storedChunkBytes (bs.map Data.frame) = storedBytes bs ∧
      rawChunkBytes (bs.map Data.frame) = expandedBytes bs ∧ m.totalCompressedSize = (storedBytes bs : Int) := by
  obtain ⟨stored, expanded⟩ := totals w.data
  have := chain_storedSize (Page.readChunk_chain (framed w).2.1).2.2
  have := w.stored
  exact ⟨stored, expanded, by omega⟩

public theorem declared_iff (w : ColumnWire l pages s footerStart field rows m span bs) :
    Declared m bs ↔ Accounted m (bs.map Data.frame) := by
  obtain ⟨stored, expanded, eq⟩ := sizes w
  have tag (b : Data) (h : b ∈ bs) : Advertises m.encodings b.frame ↔
      0 ∈ m.encodings ∧ (0 < b.definitions.length → 3 ∈ m.encodings) := by
    simp [Advertises, (w.data b h).wire.header, Data.detail, (w.data b h).plain]
  constructor
  · rintro ⟨zero, levels, total⟩
    refine ⟨?_, by omega, by omega⟩
    rintro _ mem
    obtain ⟨b, h, rfl⟩ := List.mem_map.mp mem
    exact (tag b h).mpr ⟨zero, levels b h⟩
  · rintro ⟨used, _, total⟩
    have all (b : Data) (h : b ∈ bs) := (tag b h).mp (used _ (List.mem_map_of_mem h))
    have head := (framed w).2.2
    cases bs with
    | nil => contradiction
    | cons b bs => exact ⟨(all b (.head _)).1, fun p h => (all p h).2, by omega⟩

private theorem width (h : Page.columnSpan footerStart m = some span) (absent : m.dictionaryPageOffset = none) :
    4 ≤ span.start ∧ span.start < span.stop ∧ span.stop ≤ footerStart ∧ m.dataPageOffset = (span.start : Int) ∧
      m.totalCompressedSize = (span.stop : Int) - span.start := by
  unfold Page.columnSpan Footer.checkDataSpan at h
  rw [absent, Option.getD_none] at h
  split at h
  · cases Option.some.inj h
    simp only
    omega
  · contradiction

private theorem tags (f : Page.Frame) (zero : 0 ∈ m.encodings) (ok : covers (decide (3 ∈ m.encodings)) f) :
    Advertises m.encodings f := by
  cases kind : f.value.kind <;> simp [covers, kind] at ok
  simp only [Advertises, kind]
  grind

public theorem accounted (h : scanColumn l pages maxStored maxExpanded s footerStart field rows c = .ok v) :
    FlatScan.scanColumnSnappy l (FlatScan.Snappy.decodePage pages) s footerStart field rows c = .ok v ∧
    c.metadata.codec = 1 ∧ c.metadata.dictionaryPageOffset = none ∧ c.metadata.indexPageOffset = none ∧
    rows ≤ l.maxRows ∧ ∃ pos fs, Page.columnSpan footerStart c.metadata = some pos ∧
      4 ≤ pos.start ∧ pos.start < pos.stop ∧ pos.stop ≤ footerStart ∧ pos.stop ≤ s.length ∧
      Page.readChunk l.page s pos = .ok fs ∧
      fs.head?.map (fun f => (f.header.start : Int)) = some c.metadata.dataPageOffset ∧
      Accounted c.metadata fs ∧ storedChunkBytes fs ≤ maxStored ∧ rawChunkBytes fs ≤ maxExpanded := by
  unfold scanColumn at h
  dsimp only at h
  repeat' split at h <;> try contradiction
  rename_i pos loc _ fs read size codes
  have neither : ¬ (c.metadata.dictionaryPageOffset.isSome || c.metadata.indexPageOffset.isSome) = true := by assumption
  simp at neither
  obtain ⟨absent, noIndex⟩ := neither
  obtain ⟨lo, positive, hi, off, total⟩ := width loc absent
  obtain ⟨_, bound, chain⟩ := Page.readChunk_chain read
  have bytes := chain_storedSize chain
  change ¬ c.metadata.totalUncompressedSize ≠ (rawChunkBytes fs : Int) at size
  have covered : fs.all (covers (decide (3 ∈ c.metadata.encodings))) = true := by grind
  have used := List.all_eq_true.mp covered
  have bare : FlatScan.scanColumnSnappy l (FlatScan.Snappy.decodePage pages) s footerStart field rows c = .ok v := by
    cases run : FlatScan.scanColumnSnappy l (FlatScan.Snappy.decodePage pages) s footerStart field rows c <;>
      simp_all [Except.mapError]
  exact ⟨bare, by grind, absent, noIndex, by omega, pos, fs, loc, lo, positive, hi, bound, read,
    off.symm ▸ first chain positive, ⟨fun f mem => tags f (by grind) (used f mem), by omega, by omega⟩,
    by omega, by omega⟩

public theorem complete (w : ColumnWire l pages s footerStart field rows c.metadata span bs)
    (decl : Declared c.metadata bs) (stored : storedBytes bs ≤ maxStored) (expanded : expandedBytes bs ≤ maxExpanded) :
    ∃ v, scanColumn l pages maxStored maxExpanded s footerStart field rows c = .ok v ∧
      v.cells.toList = bs.flatMap Data.slots := by
  obtain ⟨v, run, slots⟩ := bare w
  obtain ⟨pos, read, _⟩ := framed w
  have size : expandedSize (bs.map Data.frame) = expandedBytes bs := (sizes w).2.1
  have used : (bs.map Data.frame).all (covers (decide (3 ∈ c.metadata.encodings))) = true := by
    apply List.all_eq_true.mpr
    intro f mem
    obtain ⟨b, h, rfl⟩ := List.mem_map.mp mem
    have := decl.2.1 b h
    simp [covers, (w.data b h).wire.header, Data.detail, (w.data b h).plain]
    grind
  refine ⟨v, ?_, slots⟩
  simp [scanColumn, Nat.not_lt.mpr w.rowLimit, w.codec, w.noDictionary, w.noIndex, (sizes w).2.2,
    decl.2.2, Nat.not_lt.mpr stored, Nat.not_lt.mpr expanded, pos, read, size, decl.1, used, run, Except.mapError]

public theorem ok_iff (w : ColumnWire l pages s footerStart field rows c.metadata span bs) :
    scanColumn l pages maxStored maxExpanded s footerStart field rows c = .ok v ↔
      Declared c.metadata bs ∧ storedBytes bs ≤ maxStored ∧ expandedBytes bs ≤ maxExpanded ∧
        v.cells.toList = bs.flatMap Data.slots := by
  constructor
  · intro h
    obtain ⟨run, _, _, _, _, pos, fs, loc, _, _, _, _, read, _, acc, stored, expanded⟩ := accounted h
    cases Option.some.inj (loc.symm.trans (framed w).1)
    have same := Except.ok.inj (read.symm.trans (framed w).2.1)
    rw [same] at acc stored expanded
    rw [(sizes w).1] at stored
    rw [(sizes w).2.1] at expanded
    obtain ⟨_, orig, slots⟩ := bare w
    cases Except.ok.inj (orig.symm.trans run)
    exact ⟨(declared_iff w).mpr acc, stored, expanded, slots⟩
  · rintro ⟨decl, stored, expanded, eq⟩
    obtain ⟨⟨arr, n⟩, run, slots⟩ := complete w decl stored expanded
    cases v with
    | mk cells sized =>
      have same : arr = cells := by simpa using congrArg List.toArray (slots.trans eq.symm)
      subst cells
      exact run

end Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2
