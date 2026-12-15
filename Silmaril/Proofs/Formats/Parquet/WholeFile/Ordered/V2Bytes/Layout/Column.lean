module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Thms
import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted levels)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Int32ByteArrayGroup.V2Plain (dataSpan)
open DeltaPage.V2Bytes (FrameSlots)

variable {layout : FlatColumn.Layout} {s : Bytes} {xs : List (Option Bytes)}

private theorem positive (x : DeltaBinaryPacked.Stream) : 0 < x.wire.length := by
  have first : 0 < (Hybrid.uleb x.header.blockSize).length := by
    unfold Hybrid.uleb
    split <;> simp
  simp only [DeltaBinaryPacked.Stream.wire, DeltaBinaryPacked.Header.wire, List.length_append]
  omega

public theorem page_parts {l : DeltaPage.Limits} {f : Page.Frame}
    (w : FrameSlots l layout s f xs) :
    ∃ (i : Page.DataV2) (defs : Bytes) (p k : DeltaBinaryPacked.Stream) (suffixes : List Bytes),
      let payload := suffixes.flatMap Bytes.toList
      let raw := p.wire ++ (k.wire ++ payload)
      let size := defs.length + p.wire.length + k.wire.length + payload.length
      f.value.kind = .dataV2 i ∧ i.encoding = 7 ∧ i.repetitionBytes = 0 ∧ i.definitionBytes = defs.length ∧
      (0 < defs.length ↔ layout = .optional ∧ 0 < xs.length) ∧
      (FlatColumn.frameBody s f).toList = defs.toList ++ raw ∧
      0 < p.wire.length ∧ 0 < k.wire.length ∧
      DeltaByteArray.Streams l.byteArray (xs.filterMap id).length raw p k suffixes ∧
      DeltaByteArray.Reconstruction l.byteArray.valueBytes l.byteArray.decodedBytes .empty
        (p.reconstruct .int32) suffixes (xs.filterMap id) ∧
      f.value.compressedSize = size ∧ f.value.uncompressedSize = size := by
  obtain ⟨raw, ⟨defs, flat, flag, hdr, body, shape, mask, _⟩, p, k, suffixes, streams, values⟩ := w
  have used : 0 < defs.length ↔ layout = .optional ∧ 0 < xs.length := by
    rw [levels mask, List.length_map]
    cases layout <;> cases Option.some.inj shape <;> simp
  have wire := streams.bytes
  subst raw
  rw [hdr]
  refine ⟨_, defs, p, k, suffixes, rfl, rfl, rfl, rfl, used, body, positive p, positive k,
    streams, values, ?_, ?_⟩ <;> simp [Nat.add_assoc]

private theorem pages {l : DeltaPage.Limits} {fs : List Page.Frame} {ps : List (List (Option Bytes))}
    (slots : List.Forall₂ (FrameSlots l layout s) fs ps) (codes : List Int) :
    rawChunkBytes fs = storedChunkBytes fs ∧
    ((∀ f ∈ fs, Advertises codes f) ↔
      (fs ≠ [] → 7 ∈ codes) ∧ (layout = .optional → 0 < ps.flatten.length → 3 ∈ codes)) := by
  induction slots with
  | nil => simp [rawChunkBytes, storedChunkBytes]
  | @cons f ys fs rest w _ ih =>
    obtain ⟨i, defs, p, k, suffixes, kind, tag, rep, count, used, _, _, _, _, _, stored, raw⟩ := page_parts w
    have here : Advertises codes f ↔ Covers layout ys.length codes := by
      simp [Advertises, Covers, kind, rep, count, tag, used]
    constructor
    · simpa only [rawChunkBytes, storedChunkBytes, List.map_cons, List.sum_cons, raw.trans stored.symm]
        using congrArg (f.header.stop - f.header.start + f.value.compressedSize + ·) ih.1
    rw [List.forall_mem_cons, here, ih.2, List.flatten_cons, List.length_append]
    unfold Covers
    constructor
    · rintro ⟨⟨declared, a⟩, _, b⟩
      refine ⟨fun _ => declared, fun opt n => ?_⟩
      by_cases h : 0 < ys.length
      · exact a opt h
      · exact b opt (by omega)
    · rintro ⟨declared, rle⟩
      have tag7 := declared (by simp)
      exact ⟨⟨tag7, fun opt h => rle opt (by omega)⟩, fun _ => tag7, fun opt h => rle opt (by omega)⟩

public theorem column {l : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {start : Nat}
    (bounds : Footer.ColumnBounds start c) (w : DeltaPage.V2Bytes.Chunk l.column l.delta s layout g c.metadata xs) :
    ∃ p, Original l s start c p ∧ p.span = dataSpan c.metadata ∧
      c.metadata.totalCompressedSize = (storedChunkBytes p.frames : Int) ∧
      rawChunkBytes p.frames = storedChunkBytes p.frames ∧
      (∀ codes, Covers layout g.numRows.toNat codes ↔ ∀ f ∈ p.frames, Advertises codes f) ∧
      (Declared layout g.numRows.toNat c.metadata ↔ Accounted c.metadata p.frames) := by
  have interval := bounds.2.2.1
  simp only [w.dictionary, Option.getD_none, Footer.DataInterval] at interval
  have pos : Page.columnSpan start c.metadata = some (dataSpan c.metadata) := by
    simp [Page.columnSpan, w.dictionary, Footer.checkDataSpan, interval, dataSpan]
  obtain ⟨fs, ps, chain, slots, order⟩ := w.pages
  have stored := WholeFile.Ordered.Codec.V2Plain.Sizes.stored_total pos chain
  have nonempty : fs ≠ [] := by
    rintro rfl
    simp [storedChunkBytes] at stored
    omega
  have bodies := List.Forall₂.imp (fun _ _ h => h.1) slots
  have count := (DeltaPage.V2Bytes.readChunk_wire chain bodies).2.1
  rw [← order, w.length, ← w.count] at count
  have facts := pages bodies
  have eq := (facts []).1
  have used (codes : List Int) : Covers layout g.numRows.toNat codes ↔ ∀ f ∈ fs, Advertises codes f := by
    rw [(facts codes).2, ← order, w.length]
    simp [Covers, nonempty]
  refine ⟨⟨_, fs⟩, ⟨⟨pos, chain⟩, ?_, ?_, ?_, nonempty, count⟩, rfl, stored, eq, used, ?_⟩
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  simp only [Declared, Accounted, ← used, eq, stored, true_and]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout
