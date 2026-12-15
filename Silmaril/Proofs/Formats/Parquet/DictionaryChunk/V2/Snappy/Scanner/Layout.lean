module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Thms
import all Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Defs
import Silmaril.Formats.Parquet.Date.Leaf.Dictionary.Snappy.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Chunk.Thms
import Silmaril.Formats.Parquet.Page.Thms

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk DictionaryChunk.V2.Snappy DictionaryChunk.V2.Snappy.Scanner
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes chain_storedSize)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted Advertises)

variable {l : Limits} {cap : Budget} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {span : Footer.Span} {layout : FlatPage.Layout}

private theorem bound (h : locate l cap start field rows m = .ok span) :
    Page.columnSpan start m = some span ∧ m.totalCompressedSize ≤ (cap.stored : Int) ∧
      m.totalUncompressedSize ≤ (cap.expanded : Int) ∧ rows ≤ l.maxRows := by
  unfold locate at h
  repeat' split at h <;> try contradiction
  cases Except.ok.inj h
  exact ⟨by assumption, by omega, by omega, by omega⟩

private theorem width (h : Page.columnSpan start m = some span) :
    4 ≤ span.start ∧ span.start < span.stop ∧ span.stop ≤ start ∧
      m.totalCompressedSize = (span.stop : Int) - span.start := by
  unfold Page.columnSpan Footer.checkDataSpan at h
  split at h
  · cases Option.some.inj h
    simp only
    omega
  · contradiction

private theorem planned_tag {f : Page.Frame} {p : DataPage} (zero : 0 ∈ m.encodings)
    (h : plan l layout (decide (8 ∈ m.encodings)) (decide (3 ∈ m.encodings)) f = .ok p) :
    Advertises m.encodings f := by
  cases kind : f.value.kind <;> simp only [plan, kind] at h <;> try contradiction
  rename_i info
  repeat' split at h <;> try contradiction
  simp only [Advertises, kind]
  grind

private theorem bind_ok {α β ε : Type} {a : Except ε α} {f : α → Except ε β} {y : β}
    (run : (a >>= f) = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error _ => contradiction
  | ok x => exact ⟨x, rfl, run⟩

private theorem map_ok {α ε δ : Type} {a : Except ε α} {f : ε → δ} {x : α}
    (run : a.mapError f = .ok x) : a = .ok x := by
  cases a <;> simp_all [Except.mapError]

private theorem tags {fs : List Page.Frame} {ps : List DataPage} (zero : 0 ∈ m.encodings)
    (h : fs.mapM (plan l layout (decide (8 ∈ m.encodings)) (decide (3 ∈ m.encodings))) = .ok ps) :
    ∀ f ∈ fs, Advertises m.encodings f := by
  induction fs generalizing ps with
  | nil => simp
  | cons f fs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_, head, rest⟩ := bind_ok h
    obtain ⟨_, tail, _⟩ := bind_ok rest
    exact List.forall_mem_cons.mpr ⟨planned_tag zero head, ih tail⟩

variable {first : Page.Frame} {rest : List Page.Frame} {xs : List (Option Int32)}

private theorem checked (h : scanFrames l s layout rows m first rest = .ok xs) :
    m.dictionaryPageOffset = some (first.header.start : Int) ∧
    rest.head?.map (fun f => (f.header.start : Int)) = some m.dataPageOffset ∧
    m.totalUncompressedSize = (rawChunkBytes (first :: rest) : Int) ∧
    (∀ f ∈ first :: rest, Advertises m.encodings f) ∧ xs.length = rows ∧
    (layout = .required → xs.any Option.isNone = false) := by
  unfold scanFrames at h
  repeat' split at h <;> try contradiction
  obtain ⟨ps, planned, h⟩ := bind_ok h
  split at h <;> try contradiction
  obtain ⟨es, dict, h⟩ := bind_ok h
  obtain ⟨info, _, _, kind, tag, _⟩ := Date.Leaf.Dictionary.Snappy.readEntries_wire (map_ok dict)
  obtain ⟨pages, _, h⟩ := bind_ok h
  dsimp only at h
  repeat' split at h <;> try contradiction
  cases Except.ok.inj h
  have zero : 0 ∈ m.encodings := by grind
  exact ⟨by grind, by grind, by unfold rawChunkBytes; unfold expandedSize at *; grind,
    List.forall_mem_cons.mpr ⟨by simp [Advertises, kind, tag, zero], tags zero planned⟩, by grind, by grind⟩

public theorem accounted (h : Scanner.scanColumn l cap s start field rows m = .ok xs) :
    xs.length = rows ∧ rows ≤ l.maxRows ∧ (field.layout = .required → xs.any Option.isNone = false) ∧
    ∃ pos first rest, Page.columnSpan start m = some pos ∧
      4 ≤ pos.start ∧ pos.start < pos.stop ∧ pos.stop ≤ start ∧ pos.stop ≤ s.length ∧
      Page.readChunk l.page s pos = .ok (first :: rest) ∧
      m.dictionaryPageOffset = some (first.header.start : Int) ∧
      rest.head?.map (fun f => (f.header.start : Int)) = some m.dataPageOffset ∧
      Accounted m (first :: rest) ∧
      storedChunkBytes (first :: rest) ≤ cap.stored ∧ rawChunkBytes (first :: rest) ≤ cap.expanded := by
  unfold Scanner.scanColumn at h
  obtain ⟨pos, located, h⟩ := bind_ok h
  obtain ⟨fs, read, h⟩ := bind_ok h
  cases fs with
  | nil => contradiction
  | cons first rest =>
    have read := map_ok read
    obtain ⟨loc, stored, expanded, rowCap⟩ := bound located
    obtain ⟨lo, positive, hi, size⟩ := width loc
    obtain ⟨_, inSource, chain⟩ := Page.readChunk_chain read
    have bytes := chain_storedSize chain
    obtain ⟨dict, data, raw, covers, count, present⟩ := checked h
    exact ⟨count, rowCap, present, pos, first, rest, loc, lo, positive, hi, inSource, read,
      dict, data, ⟨covers, by omega, raw⟩, by omega, by omega⟩

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner
