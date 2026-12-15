module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Defs
public import Silmaril.Formats.Parquet.Date.Leaf.Dictionary.Snappy.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Page
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Admission
import Silmaril.Formats.Parquet.Page.Checksum.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Chunk.Thms

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk DictionaryChunk.V2.Snappy
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes chain_storedSize)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted Advertises)

variable {l : Limits} {s : Bytes} {footerStart rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {span : Footer.Span} {d : Dictionary} {bs : List Data}

public theorem frames (w : ColumnWire l s footerStart field rows m span d bs) :
    Page.columnSpan footerStart m = some span ∧
    Page.readChunk l.page s span = .ok (d.frame :: bs.map Data.frame) ∧
    m.dictionaryPageOffset = some (d.frame.header.start : Int) ∧
    bs.head?.map (fun b => (b.frame.header.start : Int)) = some m.dataPageOffset := by
  have pos : Page.columnSpan footerStart m = some span := by
    obtain ⟨_, _, _, _, _, _⟩ := w.frames.within
    have := w.start
    have := w.stop
    unfold Page.columnSpan Footer.checkDataSpan
    rw [w.leading, w.stored, Option.getD_some]
    split
    · congr 1
      cases span
      simp; omega
    · omega
  refine ⟨pos, Page.HeaderWire.readChunk_dictionary w.frames, by rw [w.frames.within.headerStart, w.leading], ?_⟩
  cases bs with
  | nil => exact (w.nonempty rfl).elim
  | cons b bs =>
    have chain := w.frames.data
    simp only [List.map_cons] at chain
    generalize span.stop = stop at chain
    cases chain with
    | cons h _ => simp [h.within.headerStart, w.firstData]

private theorem pages (all : ∀ b ∈ bs, b.Wire l s field.layout d.entries) :
    ((bs.map Data.frame).mapM fun f => (Internal.dataParameters field.layout f.value).map
      (fun p => DataPage.mk f { p with codec := 1 })) = .ok (bs.map (Data.page field.layout)) ∧
    (bs.map (Data.page field.layout)).mapM (Internal.decodePage l s (some d)) = .ok (bs.map Data.slots) ∧
    (field.layout = .required → (bs.flatMap Data.slots).any Option.isNone = false) := by
  induction bs with
  | nil => simp [pure, Except.pure]
  | cons b bs ih =>
    have wire := all b (.head _)
    have first : (Internal.dataParameters field.layout b.frame.value).map
        (fun p => DataPage.mk b.frame { p with codec := 1 }) = .ok (b.page field.layout) := by
      rw [wire.header]
      rfl
    obtain ⟨plan, decoded, present⟩ := ih (fun a h => all a (.tail _ h))
    simp only [List.map_cons, List.mapM_cons, first, plan, (page wire).2, decoded,
      bind, Except.bind, pure, Except.pure, true_and, List.flatMap_cons]
    exact fun req => by simp [Fallback.required wire.mask req, present req]

public theorem slots (w : ColumnWire l s footerStart field rows m span d bs) :
    Date.Leaf.Dictionary.Snappy.readEntries { toLimits := l } s d.frame = .ok d.entries.toList ∧
    ((bs.map Data.frame).mapM fun f => (Internal.dataParameters field.layout f.value).map
      (fun p => DataPage.mk f { p with codec := m.codec })) = .ok (bs.map (Data.page field.layout)) ∧
    ((bs.map (Data.page field.layout)).mapM (Internal.decodePage l s (some d))).map List.flatten =
      .ok (bs.flatMap Data.slots) ∧
    (bs.flatMap Data.slots).length = rows ∧
    (field.layout = .required → (bs.flatMap Data.slots).any Option.isNone = false) := by
  have within := Page.Checksum.payloadWithin_of_frameWithin w.frames.within w.frames.inSource
  obtain ⟨plan, decoded, present⟩ := pages w.data
  rw [w.codec, decoded]
  exact ⟨entries w.entries within, plan, rfl, w.total, present⟩

public theorem unique {pos : Footer.Span} {e : Dictionary} {cs : List Data}
    (w : ColumnWire l s footerStart field rows m span d bs)
    (v : ColumnWire l s footerStart field rows m pos e cs) :
    span = pos ∧ d = e ∧ bs.map Data.frame = cs.map Data.frame ∧
      bs.flatMap Data.slots = cs.flatMap Data.slots := by
  obtain ⟨loc, read, _⟩ := frames w
  obtain ⟨here, other, _⟩ := frames v
  cases Option.some.inj (loc.symm.trans here)
  obtain ⟨first, rest⟩ := List.cons.inj (Except.ok.inj (read.symm.trans other))
  obtain ⟨dict, plan, decode, _⟩ := slots w
  obtain ⟨dict', plan', decode', _⟩ := slots v
  rw [first, dict'] at dict
  have entries : d.entries = e.entries := by
    simpa using congrArg List.toArray (Except.ok.inj dict.symm)
  have same : d = e := by cases d; cases e; cases first; cases entries; rfl
  rw [rest, plan'] at plan
  rw [same, ← Except.ok.inj plan, decode'] at decode
  exact ⟨rfl, same, rest, Except.ok.inj decode.symm⟩

public theorem sizes (w : ColumnWire l s footerStart field rows m span d bs) :
    let fs := d.frame :: bs.map Data.frame
    storedChunkBytes fs = storedBytes s d bs ∧ rawChunkBytes fs = expandedBytes d bs ∧
      m.totalCompressedSize = (storedBytes s d bs : Int) := by
  have data (size : Page.Header → Nat) (n : ScalarPage.Sizes → Nat)
      (eq : ∀ b ∈ bs, size b.frame.value = n b.sizes) :
      ((bs.map Data.frame).map fun f => f.header.stop - f.header.start + size f.value).sum =
        (bs.map fun b => b.frame.header.stop - b.frame.header.start + n b.sizes).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun b mem => congrArg (_ + ·) (eq b mem)
  have within := Page.Checksum.payloadWithin_of_frameWithin w.frames.within w.frames.inSource
  have len : (body s d.frame).length = d.frame.value.compressedSize := (Page.Checksum.payload_exact within).2
  have stored : storedChunkBytes (d.frame :: bs.map Data.frame) = storedBytes s d bs := by
    unfold storedChunkBytes storedBytes
    rw [List.map_cons, List.sum_cons, len,
      data Page.Header.compressedSize ScalarPage.Sizes.compressed
        (fun b mem => congrArg Page.Header.compressedSize (w.data b mem).header)]
  have expanded : rawChunkBytes (d.frame :: bs.map Data.frame) = expandedBytes d bs := by
    unfold rawChunkBytes expandedBytes
    rw [List.map_cons, List.sum_cons, w.entries.size,
      data Page.Header.uncompressedSize ScalarPage.Sizes.uncompressed
        (fun b mem => congrArg Page.Header.uncompressedSize (w.data b mem).header)]
  have width := chain_storedSize (.cons w.frames.within w.frames.data.toChain)
  rw [stored] at width
  exact ⟨stored, expanded, by rw [w.stored]; omega⟩

public theorem declared_iff (w : ColumnWire l s footerStart field rows m span d bs) :
    Declared m d bs ↔ Accounted m (d.frame :: bs.map Data.frame) := by
  obtain ⟨stored, expanded, total⟩ := sizes w
  obtain ⟨_, header⟩ := w.entries.header
  have dict : Advertises m.encodings d.frame ↔ 0 ∈ m.encodings := by simp [Advertises, header]
  have data (b : Data) (mem : b ∈ bs) : Advertises m.encodings b.frame ↔
      b.tag ∈ m.encodings ∧ (0 < b.definitions.length → 3 ∈ m.encodings) := by
    simp [Advertises, (w.data b mem).header, Data.detail]
  unfold Declared Accounted
  simp only [List.forall_mem_cons, List.forall_mem_map, dict, stored, expanded, total, true_and, and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun b h => (data b h).symm

public theorem refused {limits : Snapshot.FlatInt32Dictionary.Limits} {c : Footer.ColumnChunk}
    (w : ColumnWire l s footerStart field rows c.metadata span d bs) :
    DictionaryChunk.scanColumn l s footerStart field rows c.metadata = .error .columnCodec ∧
    Snapshot.FlatInt32Dictionary.Internal.readColumn limits s footerStart field rows c = .error (.codec 1) := by
  simp [DictionaryChunk.scanColumn, Internal.scanColumnCore, Internal.readCore,
    Snapshot.FlatInt32Dictionary.Internal.readColumn, w.path, w.physical, w.codec, w.count, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy
