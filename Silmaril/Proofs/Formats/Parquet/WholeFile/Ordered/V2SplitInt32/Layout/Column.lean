module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Layout.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int32.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted levels)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Int32ByteArrayGroup.V2Plain (dataSpan)
open ByteStreamSplitPage.V2Int32 (FrameSlots Lanes)

variable {layout : FlatColumn.Layout} {s : Bytes} {xs : List (Option Int32)}

public theorem page_parts {l : ByteStreamSplitPage.Limits} {f : Page.Frame}
    (w : FrameSlots l layout s f xs) :
    ∃ (i : Page.DataV2) (defs : Bytes) (raw : List UInt8),
      let words := xs.filterMap id
      let size := defs.length + 4 * words.length
      f.value.kind = .dataV2 i ∧ i.encoding = 9 ∧ i.repetitionBytes = 0 ∧ i.definitionBytes = defs.length ∧
      i.numValues = xs.length ∧ i.numRows = xs.length ∧
      i.numNulls = (xs.map Option.isSome).count false ∧ words.length = i.numValues - i.numNulls ∧
      (layout = .required → i.numNulls = 0) ∧
      (0 < defs.length ↔ layout = .optional ∧ 0 < xs.length) ∧
      (∃ flat, layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat xs.length defs (xs.map Option.isSome)) ∧
      (FlatColumn.frameBody s f).toList = defs.toList ++ raw ∧ Lanes raw words ∧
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
    simp [lanes.wire.1]

-- The four-byte accounting law only uses the mask and the stored octets.
-- Keep the original frames and metadata, and view the signed slots as bits.
private def bits (xs : List (Option Int32)) := xs.map (Option.map Int32.toUInt32)

private theorem words (xs : List (Option Int32)) :
    (bits xs).filterMap id = (xs.filterMap id).map Int32.toUInt32 := by
  simp [bits, List.map_filterMap, Function.comp_def]

private theorem bitPages {l : ByteStreamSplitPage.Limits} {fs : List Page.Frame} {ps : List (List (Option Int32))}
    (slots : List.Forall₂ (FrameSlots l layout s) fs ps) :
    List.Forall₂ (ByteStreamSplitPage.V2Float.FrameSlots l layout s) fs (ps.map bits) := by
  induction slots with
  | nil => exact .nil
  | @cons f ys _ _ w _ ih =>
    have mask : (bits ys).map Option.isSome = ys.map Option.isSome := by
      simp [bits, List.map_map, Function.comp_def]
    obtain ⟨raw, sections, lanes⟩ := w.sections
    refine .cons ⟨?_, w.width, by simpa [words] using w.values, by simpa [words] using w.bytes⟩ ih
    rw [mask, words, ← show raw = _ from lanes]
    exact sections

public theorem column {l : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {start : Nat}
    (bounds : Footer.ColumnBounds start c) (w : Chunk l.column s layout g c.metadata xs) :
    ∃ p, Original l s start c p ∧ p.span = dataSpan c.metadata ∧ Extent layout p.frames xs ∧
      c.metadata.totalCompressedSize = (storedChunkBytes p.frames : Int) ∧
      rawChunkBytes p.frames = storedChunkBytes p.frames ∧
      (∀ codes, Covers layout g.numRows.toNat codes ↔ ∀ f ∈ p.frames, Advertises codes f) ∧
      (Declared layout g.numRows.toNat c.metadata ↔ Accounted c.metadata p.frames) := by
  have unsigned : WholeFile.Ordered.V2Float.Chunk l.column s layout g c.metadata (bits xs) := by
    obtain ⟨fs, ps, chain, slots, order⟩ := w.pages
    refine ⟨w.count, w.codec, w.declared, w.tags, w.dictionary, w.index, w.stored, w.expanded,
      w.rows, by simpa [bits] using w.length, fs, ps.map bits, chain, bitPages slots, ?_⟩
    rw [order]
    exact List.map_flatten
  obtain ⟨p, orig, span, extent, rest⟩ := WholeFile.Ordered.V2Float.Layout.column_accounting
    (l := ⟨l.snapshot, l.column, l.maxGroupCells⟩) bounds unsigned
  refine ⟨p, orig, span, ?_, rest⟩
  unfold WholeFile.Ordered.V2Float.Layout.Extent at extent
  simpa only [Extent, words, show (bits xs).length = xs.length from List.length_map ..,
    List.length_map] using extent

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
      ∃ parts, List.Forall₂ (FrameSlots (pageLimits l.column)
        (f.schema.kind i).2 f.bytes) p.frames parts ∧ xs = parts.flatten := by
  obtain ⟨_, at_, _, _, bounds, _, w⟩ := f.chunk_at j (f.ordered.length_eq ▸ hj) i
  cases Option.some.inj (loc.symm.trans at_)
  obtain ⟨fs, ps, chain, slots, order⟩ := w.pages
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
    let size := headers p.frames + definitions p.frames + 4 * (xs.filterMap id).length
    Accounted c.metadata p.frames ∧
      c.metadata.totalCompressedSize = (size : Int) ∧ c.metadata.totalUncompressedSize = (size : Int) := by
  obtain ⟨_, at_, _, _, bounds, _, w⟩ := f.chunk_at j (f.ordered.length_eq ▸ hj) i
  cases Option.some.inj (loc.symm.trans at_)
  obtain ⟨q, framed, _, extent, stored, _, _, eq⟩ := column bounds w
  have decl := geo.1 _ (List.getElem_mem hj) i c loc
  rw [same_frames orig framed]
  have size := stored.trans (congrArg Int.ofNat extent.2.1)
  exact ⟨eq.mp decl, size, decl.2.trans size⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Layout
