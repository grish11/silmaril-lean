module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open WholeFile.Ordered.V2SplitInt64 (pageLimits Root)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted levels)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Int32ByteArrayGroup.V2Plain (dataSpan)
open ByteStreamSplitPage.V2Int64 (Lanes)
open ByteStreamSplitPage.V2Int64.Snappy (FrameSlots)

variable {layout : FlatColumn.Layout} {s : Bytes} {xs : List (Option Int64)}

public theorem page_parts {l : ByteStreamSplitPage.Limits} {f : Page.Frame}
    (w : FrameSlots l layout s f xs) :
    ∃ (i : Page.DataV2) (defs : Bytes) (encoded raw : List UInt8),
      let words := xs.filterMap id
      f.value.kind = .dataV2 i ∧ i.encoding = 9 ∧ i.repetitionBytes = 0 ∧ i.definitionBytes = defs.length ∧
      i.numValues = xs.length ∧ i.numRows = xs.length ∧
      i.numNulls = (xs.map Option.isSome).count false ∧ words.length = i.numValues - i.numNulls ∧
      (layout = .required → i.numNulls = 0) ∧
      (0 < defs.length ↔ layout = .optional ∧ 0 < xs.length) ∧
      (∃ flat, layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat xs.length defs (xs.map Option.isSome)) ∧
      (FlatColumn.frameBody s f).toList = defs.toList ++ encoded ∧
      PageBody.Expands (if i.isCompressed then .snappy else .uncompressed) encoded raw ∧
      Lanes raw words ∧ (i.isCompressed = false → encoded = raw) ∧
      f.value.compressedSize = defs.length + encoded.length ∧
      f.value.uncompressedSize = defs.length + 8 * words.length := by
  obtain ⟨h, _, _, kind, _, _, _, _, _, present, _, _, _, _, _, required⟩ := w.extent
  obtain ⟨raw, ⟨defs, flat, flag, encoded, hdr, body, expand, shape, mask, _⟩, lanes⟩ := w.sections
  have used : 0 < defs.length ↔ layout = .optional ∧ 0 < xs.length := by
    rw [levels mask, List.length_map]
    cases layout <;> cases Option.some.inj shape <;> simp
  rw [hdr] at kind ⊢
  cases Page.Kind.dataV2.inj kind
  refine ⟨_, defs, encoded, raw, rfl, rfl, rfl, rfl, List.length_map .., List.length_map .., rfl, present,
    fun req => (required req).2, used, ⟨flat, shape, by simpa using mask⟩, body, expand, lanes,
    ?_, rfl, ?_⟩
  · intro off
    change flag = false at off
    subst flag
    exact expand.symm
  · rw [lanes.wire.1]

private theorem pages {l : ByteStreamSplitPage.Limits} {fs : List Page.Frame} {ps : List (List (Option Int64))}
    (slots : List.Forall₂ (FrameSlots l layout s) fs ps) (codes : List Int) :
    Extent layout fs ps.flatten ∧
    ((∀ f ∈ fs, Advertises codes f) ↔
      (fs ≠ [] → 9 ∈ codes) ∧ (layout = .optional → 0 < ps.flatten.length → 3 ∈ codes)) := by
  induction slots with
  | nil => exact ⟨⟨rfl, rfl, rfl, by simp [definitions], fun _ => rfl⟩, by simp⟩
  | @cons f ys fs rest w _ ih =>
    obtain ⟨i, defs, encoded, _, kind, tag, rep, count, rows, _, _, present, req, used,
      _, _, _, _, _, stored, raw⟩ := page_parts w
    obtain ⟨⟨slots, size, full, level, words⟩, advertised⟩ := ih
    constructor
    · constructor
      · simp [kind, FlatColumn.pageSlots, rows, slots]
      · unfold headers definitions suffixes storedChunkBytes at size ⊢
        simp only [List.map_cons, List.sum_cons, kind, count, stored]
        omega
      · unfold headers definitions rawChunkBytes at full ⊢
        simp only [List.flatten_cons, List.length_append, List.filterMap_append,
          List.map_cons, List.sum_cons, kind, count, raw]
        omega
      · unfold definitions at level ⊢
        simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, kind, count]
        rw [Nat.add_pos_iff_pos_or_pos, used, level, Nat.add_pos_iff_pos_or_pos]
        exact and_or_left.symm
      · intro h
        simp only [List.flatten_cons, List.length_append, List.filterMap_append,
          words h, present, req h, rows, Nat.sub_zero]
    have here : Advertises codes f ↔ Covers layout ys.length codes := by
      simp [Advertises, Covers, kind, rep, count, tag, used]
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

public theorem column {l : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {start : Nat}
    (bounds : Footer.ColumnBounds start c) (w : Chunk l.page l.column s layout g c.metadata xs) :
    ∃ p, Original l s start c p ∧ p.span = dataSpan c.metadata ∧ Extent layout p.frames xs ∧
      c.metadata.totalCompressedSize = (storedChunkBytes p.frames : Int) ∧
      (∀ codes, Covers layout g.numRows.toNat codes ↔ ∀ f ∈ p.frames, Advertises codes f) ∧
      (Covers layout g.numRows.toNat c.metadata.encodings ∧
        c.metadata.totalUncompressedSize = (rawChunkBytes p.frames : Int) ↔ Accounted c.metadata p.frames) := by
  have interval := bounds.2.2.1
  simp only [w.dictionary, Option.getD_none, Footer.DataInterval] at interval
  have pos : Page.columnSpan start c.metadata = some (dataSpan c.metadata) := by
    simp [Page.columnSpan, w.dictionary, Footer.checkDataSpan, interval, dataSpan]
  obtain ⟨fs, ps, chain, slots, _, order⟩ := w.pages
  have stored := WholeFile.Ordered.Codec.V2Plain.Sizes.stored_total pos chain
  have nonempty : fs ≠ [] := by
    rintro rfl
    simp [storedChunkBytes] at stored
    omega
  have facts := pages slots
  have extent : Extent layout fs xs := order.symm ▸ (facts []).1
  have count := extent.1
  rw [w.length, ← w.count] at count
  have used (codes : List Int) : Covers layout g.numRows.toNat codes ↔ ∀ f ∈ fs, Advertises codes f := by
    rw [(facts codes).2, ← order, w.length]
    simp [Covers, nonempty]
  refine ⟨⟨_, fs⟩, ⟨⟨pos, chain⟩, ?_, ?_, ?_, nonempty, count⟩, rfl, extent, stored, used, ?_⟩
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  simp only [Accounted, ← used, stored, true_and]

variable {l : Limits} {r : Root} (f : File l r)

public theorem column_extent {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    Extent (f.schema.kind i).2 p.frames xs ∧
      ∃ parts, List.Forall₂ (FrameSlots (pageLimits l.column)
        (f.schema.kind i).2 f.bytes) p.frames parts ∧ xs = parts.flatten := by
  obtain ⟨_, at_, _, _, bounds, _, w⟩ := f.chunk_at j (f.ordered.length_eq ▸ hj) i
  cases Option.some.inj (loc.symm.trans at_)
  obtain ⟨fs, ps, chain, slots, _, order⟩ := w.pages
  obtain ⟨_, framed, atSpan, _⟩ := column bounds w
  have span := (Option.some.inj (orig.1.1.symm.trans framed.1.1)).trans atSpan
  have read := Page.HeaderWire.readChunk_wire orig.1.2
  rw [span, Page.HeaderWire.readChunk_wire chain] at read
  cases Except.ok.inj read
  exact ⟨order.symm ▸ (pages slots []).1, ps, slots, order⟩

public theorem column_totals (geo : f.Geometry) {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    let baseBytes := headers p.frames + definitions p.frames
    Accounted c.metadata p.frames ∧
      c.metadata.totalCompressedSize = (↑(baseBytes + suffixes p.frames) : Int) ∧
      c.metadata.totalUncompressedSize = (↑(baseBytes + 8 * (xs.filterMap id).length) : Int) := by
  have e := (column_extent f hj i loc orig).1
  have acc := geo.1 _ (List.getElem_mem hj) c (List.mem_of_getElem? loc) p orig
  exact ⟨acc, acc.2.1.trans (congrArg Int.ofNat e.stored), acc.2.2.trans (congrArg Int.ofNat e.expanded)⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout
