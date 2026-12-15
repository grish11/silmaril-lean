module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Column
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Chunk.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk (Dictionary)
open DictionaryChunk.V2.Fallback (Data ColumnWire PlainBlock)
open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted)
open Snapshot.FlatInt32Dictionary.V2.Fallback.Layout
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes chain_storedSize)
open Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout (levels)

variable {l : DictionaryChunk.Limits} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {span : Footer.Span} {d : Dictionary} {bs : List Data}

public theorem covers_iff (w : ColumnWire l s start field rows m span d bs) (codes : List Int) :
    Covers field.layout rows bs codes ↔ ∀ f ∈ d.frame :: bs.map Data.frame, Advertises codes f := by
  have someRows : 0 < rows ↔ ∃ b ∈ bs, 0 < b.slots.length := by
    rw [← w.total, List.length_pos_iff]
    simp [List.flatMap_eq_nil_iff, List.length_pos_iff]
  obtain ⟨_, dict⟩ := w.first.header
  have page (b : Data) (mem : b ∈ bs) :
      Advertises codes b.frame ↔
        (b.page field.layout).params.encoding ∈ codes ∧
        (field.layout = .optional → 0 < b.slots.length → 3 ∈ codes) := by
    have wire := w.data b mem
    cases b with
    | indexed b =>
      simp [Advertises, Data.frame, Data.page, Data.slots, wire.header,
        DictionaryChunk.V2.Block.detail, DictionaryChunk.V2.Block.page, levels wire.mask]
    | plain b =>
      simp [Advertises, Data.frame, Data.page, Data.slots, wire.header,
        PlainBlock.detail, PlainBlock.page, levels wire.mask]
  have leading : Advertises codes d.frame ↔ 0 ∈ codes := by simp [Advertises, dict]
  simp only [List.forall_mem_cons, List.forall_mem_map, leading]
  constructor
  · rintro ⟨plain, ids, rle⟩
    refine ⟨plain, fun b mem => (page b mem).mpr
      ⟨?_, fun opt pos => rle opt (someRows.mpr ⟨b, mem, pos⟩)⟩⟩
    cases b with
    | indexed b => exact ids b mem
    | plain _ => exact plain
  · rintro ⟨plain, pages⟩
    refine ⟨plain, fun b mem => ((page (.indexed b) mem).mp (pages _ mem)).1, ?_⟩
    intro opt pos
    obtain ⟨p, hp, positive⟩ := someRows.mp pos
    exact ((page p hp).mp (pages p hp)).2 opt positive

public theorem sizes (w : ColumnWire l s start field rows m span d bs) :
    let fs := d.frame :: bs.map Data.frame
    storedChunkBytes fs = extent d bs ∧ rawChunkBytes fs = extent d bs ∧
      m.totalCompressedSize = (extent d bs : Int) := by
  have page (b : Data) (mem : b ∈ bs) :
      b.frame.value.compressedSize = bodySize b ∧ b.frame.value.uncompressedSize = bodySize b := by
    have wire := w.data b mem
    cases b <;> simp [Data.frame, bodySize, wire.header]
  have data (size : Page.Header → Nat) (eq : ∀ b ∈ bs, size b.frame.value = bodySize b) :
      ((bs.map Data.frame).map fun f => f.header.stop - f.header.start + size f.value).sum =
        (bs.map fun b => b.frame.header.stop - b.frame.header.start + bodySize b).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun b mem => congrArg (_ + ·) (eq b mem)
  obtain ⟨_, header⟩ := w.first.header
  have stored : storedChunkBytes (d.frame :: bs.map Data.frame) = extent d bs := by
    unfold storedChunkBytes extent
    rw [List.map_cons, List.sum_cons, header, data Page.Header.compressedSize (fun b h => (page b h).1)]
  have raw : rawChunkBytes (d.frame :: bs.map Data.frame) = extent d bs := by
    unfold rawChunkBytes extent
    rw [List.map_cons, List.sum_cons, header, data Page.Header.uncompressedSize (fun b h => (page b h).2)]
  have width := chain_storedSize (.cons w.first.frames.within w.first.frames.data.toChain)
  rw [stored] at width
  exact ⟨stored, raw, by rw [w.first.stored]; omega⟩

public theorem declared_iff (w : ColumnWire l s start field rows m span d bs) :
    Declared field.layout rows bs m ↔ Accounted m (d.frame :: bs.map Data.frame) := by
  obtain ⟨stored, raw, declared⟩ := sizes w
  rw [Declared, Accounted, ← covers_iff w, stored, raw, declared]
  simp

public theorem declared_of_wire (w : ColumnWire l s start field rows m span d bs)
    (h : Declared field.layout rows bs m) :
    ∀ pos e cs, ColumnWire l s start field rows m pos e cs → Declared field.layout rows cs m := by
  intro pos e cs other
  have same := Except.ok.inj ((DictionaryChunk.V2.Fallback.read_wire other).symm.trans
    (DictionaryChunk.V2.Fallback.read_wire w))
  have : pos = span := congrArg DictionaryChunk.Chunk.span same
  subst pos
  have frames := Except.ok.inj ((Page.HeaderWire.readChunk_dictionary other.first.frames).symm.trans
    (Page.HeaderWire.readChunk_dictionary w.first.frames))
  rw [declared_iff other, frames]
  exact (declared_iff w).mp h

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout
