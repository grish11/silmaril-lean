module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted levels)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Int32ByteArrayGroup.V2Plain (dataSpan)
open ByteStreamSplitPage.V2Fixed (FrameSlots Lanes)

variable {width : Nat} {layout : FlatColumn.Layout} {s : Bytes} {xs : List (Option Bytes)}

public theorem page_parts {l : ByteStreamSplitPage.Limits} {f : Page.Frame}
    (w : FrameSlots width l layout s f xs) :
    ∃ (i : Page.DataV2) (defs : Bytes) (raw : List UInt8),
      let cells := xs.filterMap id
      let size := defs.length + width * cells.length
      f.value.kind = .dataV2 i ∧ i.encoding = 9 ∧ i.repetitionBytes = 0 ∧ i.definitionBytes = defs.length ∧
      i.numValues = xs.length ∧ i.numRows = xs.length ∧
      i.numNulls = (xs.map Option.isSome).count false ∧ cells.length = i.numValues - i.numNulls ∧
      (layout = .required → i.numNulls = 0) ∧
      (0 < defs.length ↔ layout = .optional ∧ 0 < xs.length) ∧
      (∃ flat, layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat xs.length defs (xs.map Option.isSome)) ∧
      (FlatColumn.frameBody s f).toList = defs.toList ++ raw ∧ Lanes width raw cells ∧
      f.value.compressedSize = size ∧ f.value.uncompressedSize = size := by
  obtain ⟨h, kind, _, _, _, _, _, present, _, _, _, required⟩ := w.extent
  obtain ⟨raw, ⟨defs, flat, flag, hdr, body, shape, mask, _⟩, lanes⟩ := w.sections
  have used : 0 < defs.length ↔ layout = .optional ∧ 0 < xs.length := by
    rw [levels mask, List.length_map]
    cases layout <;> cases Option.some.inj shape <;> simp
  rw [hdr] at kind ⊢
  cases Page.Kind.dataV2.inj kind
  refine ⟨_, defs, raw, rfl, rfl, rfl, rfl, List.length_map .., List.length_map .., rfl, present,
    fun req => (required req).2, used, ⟨flat, shape, by simpa using mask⟩, body, lanes, ?_, ?_⟩ <;>
    simp [lanes.1]

private theorem pages {k : Kind} {l : ByteStreamSplitPage.Limits} {fs : List Page.Frame} {ps : List (List (Option Bytes))}
    (slots : List.Forall₂ (FrameSlots k.width l k.layout s) fs ps) (codes : List Int) :
    Extent k fs ps.flatten ∧ rawChunkBytes fs = storedChunkBytes fs ∧
    ((∀ f ∈ fs, Advertises codes f) ↔
      (fs ≠ [] → 9 ∈ codes) ∧ (k.layout = .optional → 0 < ps.flatten.length → 3 ∈ codes)) := by
  induction slots with
  | nil => simp [Extent, headers, definitions, rawChunkBytes, storedChunkBytes]
  | @cons f ys fs rest w _ ih =>
    obtain ⟨i, defs, _, kind, tag, rep, count, rows, _, _, present, req, used, _, _, _, stored, raw⟩ := page_parts w
    obtain ⟨⟨slots, size, level, cells⟩, same, advertised⟩ := ih
    constructor
    · unfold Extent
      simp only [List.flatten_cons, List.length_append, List.filterMap_append,
        headers, definitions, storedChunkBytes, List.map_cons, List.sum_cons,
        Function.comp_apply, FlatColumn.pageSlots, kind, count, rows, stored]
      unfold headers definitions storedChunkBytes at size
      unfold definitions at level
      refine ⟨by rw [slots], by rw [Nat.mul_add]; omega, ?_, ?_⟩
      · rw [Nat.add_pos_iff_pos_or_pos, used, level, Nat.add_pos_iff_pos_or_pos]
        exact and_or_left.symm
      · intro h
        rw [cells h, present, req h, rows, Nat.sub_zero]
    have here : Advertises codes f ↔ Covers k.layout ys.length codes := by
      simp [Advertises, Covers, kind, rep, count, tag, used]
    constructor
    · simpa only [rawChunkBytes, storedChunkBytes, List.map_cons, List.sum_cons, raw.trans stored.symm]
        using congrArg (f.header.stop - f.header.start + f.value.compressedSize + ·) same
    rw [List.forall_mem_cons, here, advertised, List.flatten_cons, List.length_append]
    unfold Covers
    constructor
    · rintro ⟨⟨declared, a⟩, _, b⟩
      refine ⟨fun _ => declared, fun opt n => ?_⟩
      by_cases h : 0 < ys.length
      · exact a opt h
      · exact b opt (by omega)
    · rintro ⟨declared, rle⟩
      have tag9 := declared (by simp)
      exact ⟨⟨tag9, fun opt h => rle opt (by omega)⟩, fun _ => tag9, fun opt h => rle opt (by omega)⟩

public theorem covered {k : Kind} {col : FlatColumn.Limits} {g : Footer.RowGroup} {m : Footer.ColumnMetadata}
    (w : Chunk col s k g m xs) : Covers k.layout g.numRows.toNat m.encodings := by
  obtain ⟨fs, ps, _, slots, used, order⟩ := w.pages
  have ads : ∀ f ∈ fs, Advertises m.encodings f := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨h, kind, tag, rep, _⟩ := (slots.get hi (slots.length_eq ▸ hi)).extent
    change fs[i].value.kind = .dataV2 h at kind
    simp only [Advertises, kind, tag, rep, Nat.zero_add]
    exact ⟨w.declared, used _ hf h kind⟩
  have levels := ((pages slots m.encodings).2.2.mp ads).2
  rw [← order, w.length] at levels
  exact ⟨w.declared, levels⟩

public theorem column {k : Kind} {l : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {start : Nat}
    (bounds : Footer.ColumnBounds start c) (w : Chunk l.column s k g c.metadata xs) :
    ∃ p, Original l s start c p ∧ p.span = dataSpan c.metadata ∧ Extent k p.frames xs ∧
      c.metadata.totalCompressedSize = (storedChunkBytes p.frames : Int) ∧
      rawChunkBytes p.frames = storedChunkBytes p.frames ∧
      (∀ codes, Covers k.layout g.numRows.toNat codes ↔ ∀ f ∈ p.frames, Advertises codes f) ∧
      (Declared k.layout g.numRows.toNat c.metadata ↔ Accounted c.metadata p.frames) := by
  obtain ⟨interval, pos⟩ := w.toSplit.span bounds
  unfold Footer.DataInterval at interval
  obtain ⟨fs, ps, chain, slots, _, order⟩ := w.pages
  have stored := WholeFile.Ordered.Codec.V2Plain.Sizes.stored_total pos chain
  have nonempty : fs ≠ [] := by
    rintro rfl
    simp [storedChunkBytes] at stored
    omega
  have facts := pages slots
  have extent : Extent k fs xs := order.symm ▸ (facts []).1
  have count := extent.1
  rw [w.length, ← w.count] at count
  have eq := (facts []).2.1
  have used (codes : List Int) : Covers k.layout g.numRows.toNat codes ↔ ∀ f ∈ fs, Advertises codes f := by
    rw [(facts codes).2.2, ← order, w.length]
    simp [Covers, nonempty]
  refine ⟨⟨_, fs⟩, ⟨⟨pos, chain⟩, ?_, ?_, ?_, nonempty, count⟩, rfl, extent, stored, eq, used, ?_⟩
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  simp only [Declared, Accounted, ← used, eq, stored, true_and]

private theorem same_frames {l : Limits} {start : Nat} {c : Footer.ColumnChunk}
    {p q : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk}
    (hp : Original l s start c p) (hq : Original l s start c q) : p.frames = q.frames := by
  have span := Option.some.inj (hp.1.1.symm.trans hq.1.1)
  have read := Page.HeaderWire.readChunk_wire hp.1.2
  rw [span, Page.HeaderWire.readChunk_wire hq.1.2] at read
  exact Except.ok.inj read.symm

variable {l : Limits} {r : Root} (f : File l r)

public theorem column_extent {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    Extent (f.schema.kind i).2 p.frames xs ∧
      ∃ parts, List.Forall₂ (FrameSlots (f.schema.kind i).2.width (pageLimits l.column)
        (f.schema.kind i).2.layout f.bytes) p.frames parts ∧ xs = parts.flatten := by
  obtain ⟨_, at_, _, _, bounds, _, w⟩ := f.chunk_at j (f.ordered.length_eq ▸ hj) i
  cases Option.some.inj (loc.symm.trans at_)
  obtain ⟨fs, ps, chain, slots, _, order⟩ := w.pages
  obtain ⟨_, framed, atSpan, extent, _⟩ := column bounds w
  have span := (Option.some.inj (orig.1.1.symm.trans framed.1.1)).trans atSpan
  have read := Page.HeaderWire.readChunk_wire orig.1.2
  rw [span, Page.HeaderWire.readChunk_wire chain] at read
  cases Except.ok.inj read
  exact ⟨same_frames framed orig ▸ extent, ps, slots, order⟩

public theorem column_totals (geo : f.Geometry) {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    let size := headers p.frames + definitions p.frames + (f.schema.kind i).2.width * (xs.filterMap id).length
    Accounted c.metadata p.frames ∧
      c.metadata.totalCompressedSize = (size : Int) ∧ c.metadata.totalUncompressedSize = (size : Int) := by
  obtain ⟨_, at_, _, _, bounds, _, w⟩ := f.chunk_at j (f.ordered.length_eq ▸ hj) i
  cases Option.some.inj (loc.symm.trans at_)
  obtain ⟨q, framed, _, extent, stored, _, _, eq⟩ := column bounds w
  have eqSize := geo.1 _ (List.getElem_mem hj) i c loc
  rw [same_frames orig framed]
  have size := stored.trans (congrArg Int.ofNat extent.2.1)
  exact ⟨eq.mp ⟨covered w, eqSize⟩, size, eqSize.trans size⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout
