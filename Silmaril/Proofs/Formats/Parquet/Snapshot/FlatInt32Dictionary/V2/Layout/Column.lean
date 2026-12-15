module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Chunk.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk (Dictionary)
open DictionaryChunk.V2 (Block ColumnWire)
open Snapshot.FlatInt32Dictionary.V2.Layout
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes chain_storedSize)

private theorem hybrid_bytes {n : Nat} {bytes : List UInt8} {levels : List Nat}
    (w : Hybrid.Wire 1 n bytes levels) : 0 < bytes.length ↔ 0 < n := by
  have header (v : Nat) : 0 < (Hybrid.uleb v).length := by
    unfold Hybrid.uleb
    split <;> simp
  cases w with
  | empty => simp
  | @next _ r _ _ pos _ _ _ =>
    have here : 0 < (r.wire 1).length := by
      cases r <;> simp only [Hybrid.Run.wire, List.length_append] <;>
        exact Nat.lt_of_lt_of_le (header _) (Nat.le_add_right _ _)
    simp only [List.length_append]
    omega

private theorem levels {b : Block} {s : Bytes} {layout : FlatPage.Layout} {entries : Array Int32}
    (w : b.Wire s layout entries) :
    0 < b.definitions.length ↔ layout = .optional ∧ 0 < b.slots.length := by
  cases layout with
  | required => simp [w.mask.1]
  | optional =>
    obtain ⟨_, wire, _⟩ := w.mask
    simpa using hybrid_bytes wire

variable {l : DictionaryChunk.Limits} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {span : Footer.Span} {d : Dictionary} {bs : List Block}

public theorem covers_iff (w : ColumnWire l s start field rows m span d bs) (codes : List Int) :
    Covers field.layout rows codes ↔ ∀ f ∈ d.frame :: bs.map Block.frame, Advertises codes f := by
  have someRows : 0 < rows ↔ ∃ b ∈ bs, 0 < b.slots.length := by
    rw [← w.total, List.length_pos_iff]
    simp [List.flatMap_eq_nil_iff, List.length_pos_iff]
  obtain ⟨sorted, dict⟩ := w.header
  have page (b : Block) (mem : b ∈ bs) :
      Advertises codes b.frame ↔
        8 ∈ codes ∧ (field.layout = .optional → 0 < b.slots.length → 3 ∈ codes) := by
    simp [Advertises, (w.data b mem).header, Block.detail, levels (w.data b mem)]
  simp only [List.forall_mem_cons, List.forall_mem_map]
  have leading : Advertises codes d.frame ↔ 0 ∈ codes := by simp [Advertises, dict]
  rw [leading]
  constructor
  · rintro ⟨plain, ids, rle⟩
    exact ⟨plain, fun b mem => (page b mem).mpr
      ⟨ids, fun opt pos => rle opt (someRows.mpr ⟨b, mem, pos⟩)⟩⟩
  · rintro ⟨plain, pages⟩
    obtain ⟨b, mem⟩ := List.exists_mem_of_ne_nil bs w.nonempty
    refine ⟨plain, ((page b mem).mp (pages b mem)).1, ?_⟩
    intro opt pos
    obtain ⟨p, hp, positive⟩ := someRows.mp pos
    exact ((page p hp).mp (pages p hp)).2 opt positive

public theorem sizes (w : ColumnWire l s start field rows m span d bs) :
    let fs := d.frame :: bs.map Block.frame
    storedChunkBytes fs = extent d bs ∧ rawChunkBytes fs = extent d bs ∧
      m.totalCompressedSize = (extent d bs : Int) := by
  have data (size : Page.Header → Nat)
      (eq : ∀ b ∈ bs, size b.frame.value = b.size) :
      ((bs.map Block.frame).map fun f => f.header.stop - f.header.start + size f.value).sum =
        (bs.map fun b => b.frame.header.stop - b.frame.header.start +
          b.definitions.length + 1 + b.runs.length).sum := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro b mem
    simp only [Function.comp_apply, eq b mem, Block.size, List.length_cons]
    omega
  obtain ⟨sorted, header⟩ := w.header
  have stored : storedChunkBytes (d.frame :: bs.map Block.frame) = extent d bs := by
    unfold storedChunkBytes extent
    rw [List.map_cons, List.sum_cons, header,
      data Page.Header.compressedSize (fun b mem => congrArg Page.Header.compressedSize (w.data b mem).header)]
  have raw : rawChunkBytes (d.frame :: bs.map Block.frame) = extent d bs := by
    unfold rawChunkBytes extent
    rw [List.map_cons, List.sum_cons, header,
      data Page.Header.uncompressedSize (fun b mem => congrArg Page.Header.uncompressedSize (w.data b mem).header)]
  have width := chain_storedSize (.cons w.frames.within w.frames.data.toChain)
  rw [stored] at width
  exact ⟨stored, raw, by rw [w.stored]; omega⟩

public theorem declared_iff (w : ColumnWire l s start field rows m span d bs) :
    Declared field.layout rows m ↔ Accounted m (d.frame :: bs.map Block.frame) := by
  obtain ⟨stored, raw, declared⟩ := sizes w
  rw [Declared, Accounted, ← covers_iff w, stored, raw, declared]
  simp

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout
