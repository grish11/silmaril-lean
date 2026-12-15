module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Column
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Chunk.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Mixed
open Snapshot.FlatInt32Dictionary.V2.Mixed.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted)
open DictionaryChunk.V2.Fallback (PlainBlock)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes chain_storedSize)
open Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout (levels)

variable {l : Limits} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {chunk : Chunk}

public theorem plain_nonempty {p : Snapshot.FlatInt32.Limits} {span : Footer.Span} {bs : List PlainBlock}
    (w : PlainWire p s start field rows m span bs) : bs ≠ [] := by
  have width := chain_storedSize w.frames.2.2.2.toChain
  have := w.positive
  rintro rfl
  simp [storedChunkBytes] at width
  omega

public theorem covers_iff (w : chunk.Wire l s start field rows m) (codes : List Int) :
    Covers field.layout rows chunk codes ↔ ∀ f ∈ chunk.frames, Advertises codes f := by
  cases chunk with
  | dictionary _ _ _ => exact V2.Fallback.Layout.covers_iff w codes
  | plain pos bs =>
    have someRows : 0 < rows ↔ ∃ b ∈ bs, 0 < b.slots.length := by
      rw [← w.total, List.length_pos_iff]
      simp [List.flatMap_eq_nil_iff, List.length_pos_iff]
    have page (b : PlainBlock) (mem : b ∈ bs) :
        Advertises codes b.frame ↔ 0 ∈ codes ∧ (field.layout = .optional → 0 < b.slots.length → 3 ∈ codes) := by
      simp [Advertises, (w.data b mem).header, PlainBlock.detail, levels (w.data b mem).mask]
    simp only [Chunk.frames, List.forall_mem_map]
    constructor
    · rintro ⟨plain, rle⟩ b mem
      exact (page b mem).mpr ⟨plain, fun opt n => rle opt (someRows.mpr ⟨b, mem, n⟩)⟩
    · intro pages
      obtain ⟨b, mem⟩ := List.exists_mem_of_ne_nil bs (plain_nonempty w)
      refine ⟨((page b mem).mp (pages b mem)).1, fun opt n => ?_⟩
      obtain ⟨a, ha, positive⟩ := someRows.mp n
      exact ((page a ha).mp (pages a ha)).2 opt positive

public theorem sizes (w : chunk.Wire l s start field rows m) :
    storedChunkBytes chunk.frames = extent chunk ∧ rawChunkBytes chunk.frames = extent chunk ∧
      m.totalCompressedSize = (extent chunk : Int) := by
  cases chunk with
  | dictionary _ _ _ => exact V2.Fallback.Layout.sizes w
  | plain pos bs =>
    have data (size : Page.Header → Nat) (eq : ∀ b ∈ bs, size b.frame.value = b.size) :
        ((bs.map PlainBlock.frame).map fun f => f.header.stop - f.header.start + size f.value).sum =
          extent (.plain pos bs) := by
      rw [List.map_map, extent]
      congr 1
      exact List.map_congr_left fun b mem => congrArg (_ + ·) (eq b mem)
    have stored : storedChunkBytes (bs.map PlainBlock.frame) = extent (.plain pos bs) :=
      data Page.Header.compressedSize (fun b h => congrArg Page.Header.compressedSize (w.data b h).header)
    have raw : rawChunkBytes (bs.map PlainBlock.frame) = extent (.plain pos bs) :=
      data Page.Header.uncompressedSize (fun b h => congrArg Page.Header.uncompressedSize (w.data b h).header)
    have width := chain_storedSize (PlainWire.frames w).2.2.2.toChain
    rw [stored] at width
    exact ⟨stored, raw, by rw [w.stored]; omega⟩

public theorem declared_iff (w : chunk.Wire l s start field rows m) :
    Declared field.layout rows chunk m ↔ Accounted m chunk.frames := by
  obtain ⟨stored, raw, total⟩ := sizes w
  rw [Declared, Accounted, ← covers_iff w, stored, raw, total]
  simp

public theorem read (w : chunk.Wire l s start field rows m) :
    Page.readChunk (framing l m) s chunk.span = .ok chunk.frames := by
  obtain ⟨mode, _, _, frames, _⟩ := w.frames
  unfold framing
  rw [mode]
  cases chunk <;> exact frames

public theorem declared_of_wire (w : chunk.Wire l s start field rows m) (h : Declared field.layout rows chunk m) :
    ∀ other : Chunk, other.Wire l s start field rows m → Declared field.layout rows other m := by
  intro other wire
  have pos := Option.some.inj (wire.frames.2.2.1.symm.trans w.frames.2.2.1)
  have fs := read wire
  rw [pos, read w] at fs
  rw [declared_iff wire, ← Except.ok.inj fs]
  exact (declared_iff w).mp h

public theorem plain_without_levels_tag {c : Footer.ColumnChunk} {span : Footer.Span}
    {bs : List DictionaryChunk.V2.Fallback.PlainBlock}
    (w : PlainWire l.plain s start field rows c.metadata span bs)
    (opt : field.layout = .optional) (pos : 0 < rows) :
    let changed := { c with metadata := { c.metadata with encodings := [0] } }
    (∃ v, Internal.readColumn l s start field rows changed = .ok v ∧
      v.cells.toList = (Chunk.plain span bs).slots) ∧
    ¬ V2.Layout.Accounted changed.metadata (Chunk.plain span bs).frames := by
  intro changed
  have wire : (Chunk.plain span bs).Wire l s start field rows changed.metadata :=
    { w with allowed := by simp [changed], plain := by simp [changed] }
  refine ⟨readColumn_wire wire, ?_⟩
  rw [← declared_iff wire]
  simp [Declared, Covers, changed, opt, pos]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout
