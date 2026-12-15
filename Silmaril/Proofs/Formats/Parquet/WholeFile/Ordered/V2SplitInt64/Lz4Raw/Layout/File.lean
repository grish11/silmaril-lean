module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open WholeFile.Ordered.V2SplitInt64 (Root leaf)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout (certificate_iff geometry_iff)
open Int32ByteArrayGroup.V2Plain (dataSpan)

section Column
open WholeFile.Ordered.V2SplitInt64 (pageLimits)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted levels)
open Page.HeaderWire (ChunkFrames)
open ByteStreamSplitPage.V2Int64.Lz4Raw (FrameSlots)

variable {l : Limits} {s : Bytes} {c : Footer.ColumnChunk} {start : Nat} {fs : List Page.Frame}

-- Only the framing projection occurs in the shared Original predicate.
private def framing (l : Limits) : WholeFile.Ordered.V2SplitInt64.Zstd.Limits :=
  ⟨l.toLimits, ⟨0, 0, ⟨0, 0⟩⟩, 0, 0, 0, 0⟩

public theorem original (bounds : Footer.ColumnBounds start c) (dict : c.metadata.dictionaryPageOffset = none)
    (chain : ChunkFrames l.column.framing s (dataSpan c.metadata) fs)
    (count : (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = c.metadata.numValues.toNat) :
    Original l s start c ⟨dataSpan c.metadata, fs⟩ :=
  WholeFile.Ordered.V2SplitInt64.Zstd.Layout.original (l := framing l) bounds dict chain count

public theorem column_parts {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk}
    (orig : Original l s start c p) (split : ∀ f ∈ p.frames, Split f) :
    let baseBytes := headers p.frames + definitions p.frames
    c.metadata.totalCompressedSize = (↑(baseBytes + suffixes p.frames) : Int) ∧
    (Accounted c.metadata p.frames ↔ 9 ∈ c.metadata.encodings ∧
      (0 < definitions p.frames → 3 ∈ c.metadata.encodings) ∧
      c.metadata.totalUncompressedSize = (↑(baseBytes + expandedSuffixes p.frames) : Int)) :=
  WholeFile.Ordered.V2SplitInt64.Zstd.Layout.column_parts (l := framing l) orig split

public theorem slots {layout : FlatColumn.Layout} {parts : List (List (Option Int64))}
    (pages : List.Forall₂ (FrameSlots (pageLimits l.column) layout s) fs parts) :
    (∀ f ∈ fs, Split f) ∧ (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = parts.flatten.length ∧
      expandedSuffixes fs = 8 * (parts.flatten.filterMap id).length ∧
      (0 < definitions fs ↔ layout = .optional ∧ 0 < parts.flatten.length) ∧
      (layout = .required → (parts.flatten.filterMap id).length = parts.flatten.length) := by
  induction pages with
  | nil => simp [expandedSuffixes, definitions]
  | @cons f xs fs ps w _ ih =>
    obtain ⟨i, _, _, kind, tag, rep, rows, count, _, present, _, raw, _, _, _, req⟩ := w.extent
    obtain ⟨_, ⟨defs, flat, _, _, hdr, _, _, shape, mask, _⟩, _⟩ := w.sections
    have used : 0 < i.definitionBytes ↔ layout = .optional ∧ 0 < xs.length := by
      rw [hdr] at kind
      cases Page.Kind.dataV2.inj kind
      change 0 < defs.length ↔ _
      rw [levels mask, List.length_map]
      cases layout <;> cases Option.some.inj shape <;> simp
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

end Column

variable {l : Limits} {r : Root} (o : Origin l r)

private theorem width (g : Footer.RowGroup) (hg : g ∈ o.metadata.rowGroups) :
    g.columns.length = o.schema.width := by
  simpa [o.leaves] using congrArg List.length (o.valid.groups g hg).2.2.1

public theorem check_groups :
    check l o.schema o.bytes = groupsOK l o.bytes o.footer.start o.metadata.rowGroups := by
  obtain ⟨s, opened, _, pos, md, bs, bound, _⟩ := o.opened
  simp [check, opened, bound, pos, md]

public theorem equivalence (chains : o.Chains) :
    (o.Geometry ↔ check l o.schema o.bytes = true) ∧
      (check l o.schema o.bytes = true ↔ o.LocalLayout) := by
  have all : ∀ g ∈ o.metadata.rowGroups, ∀ c ∈ g.columns, ∃ p, Original l o.bytes o.footer.start c p := by
    intro g hg c hc
    obtain ⟨_, _, _, _, p, orig, _⟩ := chains g hg c hc
    exact ⟨p, orig⟩
  rw [check_groups]
  exact ⟨geometry_iff all, (certificate_iff (width o) all).trans
    ⟨fun h => ⟨chains, h⟩, fun h => h.2⟩⟩

public theorem column_totals (cert : o.LocalLayout) (j : Nat) (hj : j < o.metadata.rowGroups.length)
    (i : Fin o.schema.width) :
    let g := o.metadata.rowGroups[j]
    ∃ c p, g.columns[i.val]? = some c ∧ c.metadata.pathInSchema = [(o.schema.kind i).1] ∧
      c.metadata.physicalType = .int64 ∧ c.metadata.codec = 7 ∧ c.metadata.numValues = g.numRows ∧
      Original l o.bytes o.footer.start c p ∧ p.span = dataSpan c.metadata ∧
      (∀ a ∈ p.frames, Split a) ∧ 9 ∈ c.metadata.encodings ∧
      (0 < definitions p.frames → 3 ∈ c.metadata.encodings) ∧
      c.metadata.totalCompressedSize = (↑(headers p.frames + definitions p.frames + suffixes p.frames) : Int) ∧
      c.metadata.totalUncompressedSize = (↑(headers p.frames + definitions p.frames + expandedSuffixes p.frames) : Int) := by
  have mem := List.getElem_mem hj
  have hi : i.val < o.metadata.rowGroups[j].columns.length := by rw [width o _ mem]; exact i.isLt
  have loc := List.getElem?_eq_getElem hi
  have hc := List.getElem_mem hi
  obtain ⟨codec, count, dict, _, p, orig, split⟩ := cert.1 _ mem _ hc
  obtain ⟨_, _, paths, bounds⟩ := o.valid.groups _ mem
  have pos : o.metadata.schema.tail[i.val]? = some (leaf (o.schema.kind i)) := by simp [o.leaves]
  have pair := congrArg (fun xs => xs[i.val]?) paths
  simp only [List.getElem?_map, loc, pos, Option.map_some, Option.some.injEq, Prod.mk.injEq] at pair
  have span := orig.1.1
  have interval := (bounds _ hc).2.2.1
  simp only [dict, Option.getD_none, Footer.DataInterval] at interval
  simp [Page.columnSpan, dict, Footer.checkDataSpan, interval] at span
  obtain ⟨stored, test⟩ := column_parts orig split
  have eq := equivalence o cert.1
  have geo := eq.1.mpr (eq.2.mpr cert)
  obtain ⟨tag, rle, expanded⟩ := test.mp (geo.1 _ mem _ hc p orig)
  exact ⟨_, p, loc, pair.1, pair.2, codec, count, orig, span.symm, split, tag, rle, stored, expanded⟩

variable (f : File l r)

public theorem chains : f.toOrigin.Chains := by
  intro g hg c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨_, pos, _, _, bounds, _, w⟩ :=
    f.chunk_at j (f.ordered.length_eq ▸ hj) ⟨i, width f.toOrigin _ (List.getElem_mem hj) ▸ hi⟩
  cases Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans pos)
  obtain ⟨fs, ps, chain, pages, _, order⟩ := w.pages
  obtain ⟨split, count, _⟩ := slots pages
  rw [← order, w.length, ← w.count] at count
  exact ⟨w.codec, w.count, w.dictionary, w.index, _, original bounds w.dictionary chain count, split⟩

public theorem column_values {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    expandedSuffixes p.frames = 8 * (xs.filterMap id).length ∧
      (0 < definitions p.frames ↔ (f.schema.kind i).2 = .optional ∧ 0 < xs.length) ∧
      ((f.schema.kind i).2 = .required → (xs.filterMap id).length = xs.length) := by
  obtain ⟨_, at_, _, _, bounds, _, w⟩ := f.chunk_at j (f.ordered.length_eq ▸ hj) i
  cases Option.some.inj (loc.symm.trans at_)
  obtain ⟨fs, ps, chain, pages, _, order⟩ := w.pages
  obtain ⟨_, count, rel⟩ := slots pages
  rw [← order, w.length, ← w.count] at count
  have same := Option.some.inj (orig.1.1.symm.trans (original bounds w.dictionary chain count).1.1)
  have other := orig.1.2
  rw [same] at other
  rw [other.unique chain]
  exact order.symm ▸ rel

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout
