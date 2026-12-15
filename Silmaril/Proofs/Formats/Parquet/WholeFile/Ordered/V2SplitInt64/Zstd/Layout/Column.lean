module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.Defs
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Zstd.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Thms
import Silmaril.Formats.Parquet.Page.Checksum.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open WholeFile.Ordered.V2SplitInt64 (pageLimits)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted levels)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Int32ByteArrayGroup.V2Plain (dataSpan)
open Page.HeaderWire
open ByteStreamSplitPage.V2Int64.Zstd (FrameSlots)

variable {l : Limits} {s : Bytes} {c : Footer.ColumnChunk} {start : Nat} {fs : List Page.Frame}

public theorem original (bounds : Footer.ColumnBounds start c) (dict : c.metadata.dictionaryPageOffset = none)
    (chain : ChunkFrames l.column.framing s (dataSpan c.metadata) fs)
    (count : (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = c.metadata.numValues.toNat) :
    Original l s start c ⟨dataSpan c.metadata, fs⟩ := by
  have interval := bounds.2.2.1
  simp only [dict, Option.getD_none, Footer.DataInterval] at interval
  have pos : Page.columnSpan start c.metadata = some (dataSpan c.metadata) := by
    simp [Page.columnSpan, dict, Footer.checkDataSpan, interval, dataSpan]
  have stored := WholeFile.Ordered.Codec.V2Plain.Sizes.stored_total pos chain
  refine ⟨⟨pos, chain⟩, ?_, ?_, ?_, ?_, count⟩
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  · rintro rfl
    simp [storedChunkBytes] at stored
    omega

public theorem page_sizes {lim : Page.Limits} {span : Footer.Span} {cursor : Nat}
    {a : Page.Frame} {i : Page.DataV2} (w : WireFrame lim s span cursor a)
    (kind : a.value.kind = .dataV2 i) (flat : i.repetitionBytes = 0) :
    a.value.compressedSize = i.definitionBytes + suffixes [a] ∧
      a.value.uncompressedSize = i.definitionBytes + expandedSuffixes [a] ∧
      (i.isCompressed = false → suffixes [a] = expandedSuffixes [a]) := by
  obtain ⟨_, _, _, hdr⟩ := w.headerWire
  obtain ⟨_, _, _, eq, fields⟩ := hdr.detail
  cases Page.Kind.dataV2.inj (kind.symm.trans eq)
  obtain ⟨stored, expanded, raw⟩ := fields.lengths
  simp only [flat, Nat.add_zero] at stored expanded
  simp only [suffixes, expandedSuffixes, List.map_singleton, List.sum_singleton, kind]
  exact ⟨by omega, by omega, fun off => by rw [raw off]⟩

public theorem page_slice {lim : Page.Limits} {span : Footer.Span} {cursor : Nat}
    {a : Page.Frame} {i : Page.DataV2} (w : WireFrame lim s span cursor a) (bound : span.stop ≤ s.length)
    (kind : a.value.kind = .dataV2 i) (flat : i.repetitionBytes = 0) :
    let body := (FlatColumn.frameBody s a).toList
    (body.take i.definitionBytes).length = i.definitionBytes ∧
      (body.drop i.definitionBytes).length = suffixes [a] := by
  have size := (Page.Checksum.payload_exact (Page.Checksum.payloadWithin_of_frameWithin w.within bound)).2
  change (FlatColumn.frameBody s a).length = a.value.compressedSize at size
  simp only [List.length_take, List.length_drop, Bytes.length_toList, size, (page_sizes w kind flat).1]
  omega

private theorem tallies {lim : Page.Limits} {span : Footer.Span} {a b : Nat}
    (wire : WireChain lim s span a b fs) (split : ∀ f ∈ fs, Split f) (codes : List Int) :
    storedChunkBytes fs = headers fs + definitions fs + suffixes fs ∧
    rawChunkBytes fs = headers fs + definitions fs + expandedSuffixes fs ∧
    ((∀ f ∈ fs, Advertises codes f) ↔ (fs ≠ [] → 9 ∈ codes) ∧ (0 < definitions fs → 3 ∈ codes)) := by
  induction wire with
  | nil => exact ⟨rfl, rfl, by simp [definitions]⟩
  | @cons _ _ f rest here _ ih =>
    obtain ⟨_, i, kind, tag, flat, _⟩ := split f (.head _)
    obtain ⟨x, y, _⟩ := page_sizes here kind flat
    obtain ⟨stored, expanded, used⟩ := ih (fun f h => split f (.tail _ h))
    refine ⟨?_, ?_, ?_⟩
    · unfold storedChunkBytes headers definitions suffixes at stored ⊢
      simp only [suffixes, List.map_singleton, List.sum_singleton, kind] at x
      simp only [List.map_cons, List.sum_cons, kind]
      omega
    · unfold rawChunkBytes headers definitions expandedSuffixes at expanded ⊢
      simp only [expandedSuffixes, List.map_singleton, List.sum_singleton, kind] at y
      simp only [List.map_cons, List.sum_cons, kind]
      omega
    · rw [List.forall_mem_cons, used]
      simp [Advertises, kind, tag, flat, definitions, Nat.add_pos_iff_pos_or_pos]
      constructor
      · exact fun h => ⟨h.1.1, fun use => use.elim h.1.2 h.2.2⟩
      · exact fun h => ⟨⟨h.1, fun x => h.2 (.inl x)⟩, fun _ => h.1, fun x => h.2 (.inr x)⟩

public theorem column_parts {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk}
    (orig : Original l s start c p) (split : ∀ f ∈ p.frames, Split f) :
    let baseBytes := headers p.frames + definitions p.frames
    c.metadata.totalCompressedSize = (↑(baseBytes + suffixes p.frames) : Int) ∧
    (Accounted c.metadata p.frames ↔ 9 ∈ c.metadata.encodings ∧
      (0 < definitions p.frames → 3 ∈ c.metadata.encodings) ∧
      c.metadata.totalUncompressedSize = (↑(baseBytes + expandedSuffixes p.frames) : Int)) := by
  obtain ⟨stored, expanded, tags⟩ := tallies orig.1.2.2.2.2 split c.metadata.encodings
  have size := WholeFile.Ordered.Codec.V2Plain.Sizes.stored_total orig.1.1 orig.1.2
  exact ⟨size.trans (congrArg Int.ofNat stored), by
    simp [Accounted, tags, size, expanded, orig.2.2.2.2.1, and_assoc]⟩

public theorem slots {layout : FlatColumn.Layout} {parts : List (List (Option Int64))}
    (pages : List.Forall₂ (FrameSlots l.page.compression (pageLimits l.column) layout s) fs parts) :
    (∀ f ∈ fs, Split f) ∧ (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = parts.flatten.length ∧
      expandedSuffixes fs = 8 * (parts.flatten.filterMap id).length ∧
      (0 < definitions fs ↔ layout = .optional ∧ 0 < parts.flatten.length) ∧
      (layout = .required → (parts.flatten.filterMap id).length = parts.flatten.length) := by
  induction pages with
  | nil => simp [expandedSuffixes, definitions]
  | @cons f xs fs ps w _ ih =>
    obtain ⟨i, defs, _, _, kind, tag, rep, rows, count, _, present, _, raw, len, _, ⟨flat, shape, mask⟩,
      _, _, req⟩ := w.extent
    have used : 0 < i.definitionBytes ↔ layout = .optional ∧ 0 < xs.length := by
      rw [len, levels mask]
      cases layout <;> cases Option.some.inj shape <;> simp
    obtain ⟨_, ⟨_, _, _, _, hdr, _⟩, _⟩ := w.sections
    have crc : f.value.crc = none := by rw [hdr]
    obtain ⟨ok, n, size, level, words⟩ := ih
    refine ⟨List.forall_mem_cons.mpr ⟨⟨crc, i, kind, tag, rep, rows.trans count.symm⟩, ok⟩,
      by simp [kind, FlatColumn.pageSlots, count, n], ?_, ?_, ?_⟩
    · unfold expandedSuffixes at size ⊢
      simp only [List.flatten_cons, List.length_append, List.filterMap_append, List.map_cons, List.sum_cons, kind]
      omega
    · unfold definitions at level ⊢
      simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, kind]
      rw [Nat.add_pos_iff_pos_or_pos, used, level, Nat.add_pos_iff_pos_or_pos]
      exact and_or_left.symm
    · intro h
      simp only [List.flatten_cons, List.length_append, List.filterMap_append,
        words h, present, (req h).2, count, Nat.sub_zero]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout
