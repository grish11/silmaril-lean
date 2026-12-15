module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted levels)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Int32ByteArrayGroup.V2Plain (dataSpan)
open DeltaPage.V2Packed (FrameSlots)

variable {layout : FlatColumn.Layout} {s : Bytes} {xs : List (Option Int64)}

public theorem page_parts {l : DeltaPage.Limits} {f : Page.Frame}
    (w : FrameSlots .int64 l layout s f xs) :
    ∃ (i : Page.DataV2) (defs : Bytes) (x : DeltaBinaryPacked.Stream),
      f.value.kind = .dataV2 i ∧ i.encoding = 5 ∧ i.repetitionBytes = 0 ∧ i.definitionBytes = defs.length ∧
      (0 < defs.length ↔ layout = .optional ∧ 0 < xs.length) ∧
      (FlatColumn.frameBody s f).toList = defs.toList ++ x.wire ∧
      0 < x.wire.length ∧ x.Valid .int64 l.binaryPacked (xs.filterMap id).length ∧ xs.filterMap id = x.reconstruct .int64 ∧
      f.value.compressedSize = defs.length + x.wire.length ∧ f.value.uncompressedSize = defs.length + x.wire.length := by
  obtain ⟨x, ⟨defs, flat, flag, hdr, body, shape, mask, _⟩, _, valid, values⟩ := w
  have used : 0 < defs.length ↔ layout = .optional ∧ 0 < xs.length := by
    rw [levels mask, List.length_map]
    cases layout <;> cases Option.some.inj shape <;> simp
  have first : 0 < (Hybrid.uleb x.header.blockSize).length := by
    unfold Hybrid.uleb
    split <;> simp
  have positive : 0 < x.wire.length := by
    simp only [DeltaBinaryPacked.Stream.wire, DeltaBinaryPacked.Header.wire, List.length_append]
    omega
  rw [hdr]
  exact ⟨_, defs, x, rfl, rfl, rfl, rfl, used, body, positive, valid, values, rfl, rfl⟩

private theorem pages {l : DeltaPage.Limits} {fs : List Page.Frame} {ps : List (List (Option Int64))}
    (slots : List.Forall₂ (FrameSlots .int64 l layout s) fs ps) (codes : List Int) :
    rawChunkBytes fs = storedChunkBytes fs ∧
    ((∀ f ∈ fs, Advertises codes f) ↔
      (fs ≠ [] → 5 ∈ codes) ∧ (layout = .optional → 0 < ps.flatten.length → 3 ∈ codes)) := by
  induction slots with
  | nil => simp [rawChunkBytes, storedChunkBytes]
  | @cons f ys fs rest w _ ih =>
    obtain ⟨i, defs, x, kind, tag, rep, count, used, _, _, _, _, stored, raw⟩ := page_parts w
    have here : Advertises codes f ↔ Covers layout ys.length codes := by
      simp [Advertises, Covers, kind, rep, count, tag, used]
    constructor
    · simpa only [rawChunkBytes, storedChunkBytes, List.map_cons, List.sum_cons, stored, raw]
        using congrArg (f.header.stop - f.header.start + (defs.length + x.wire.length) + ·) ih.1
    rw [List.forall_mem_cons, here, ih.2, List.flatten_cons, List.length_append]
    unfold Covers
    constructor
    · rintro ⟨⟨packed, a⟩, _, b⟩
      refine ⟨fun _ => packed, fun opt n => ?_⟩
      by_cases h : 0 < ys.length
      · exact a opt h
      · exact b opt (by omega)
    · rintro ⟨packed, rle⟩
      have tag5 := packed (by simp)
      exact ⟨⟨tag5, fun opt h => rle opt (by omega)⟩, fun _ => tag5, fun opt h => rle opt (by omega)⟩

public theorem column {l : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {start : Nat}
    (bounds : Footer.ColumnBounds start c) (w : Chunk l s layout g c.metadata xs)
    (rows : xs.length = g.numRows.toNat) :
    ∃ p, Original l s start c p ∧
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
  have facts := pages (List.Forall₂.imp (fun _ _ h => h.1) slots)
  have eq := (facts []).1
  have used (codes : List Int) : Covers layout g.numRows.toNat codes ↔ ∀ f ∈ fs, Advertises codes f := by
    rw [(facts codes).2, ← order, rows]
    simp [Covers, nonempty]
  refine ⟨⟨_, fs⟩, ⟨⟨pos, chain⟩, ?_, ?_, ?_, nonempty⟩, stored, eq, used, ?_⟩
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  · dsimp [dataSpan]; omega
  simp only [Declared, Accounted, ← used, eq, stored, true_and]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout
