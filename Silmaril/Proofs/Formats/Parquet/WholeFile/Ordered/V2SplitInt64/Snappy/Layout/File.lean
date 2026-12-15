module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.Column
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open WholeFile.Ordered.V2SplitInt64 (Root)
open WholeFile.Ordered.V2SplitInt64.Snappy
open WholeFile.Ordered.V2SplitInt64.Snappy.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted ordered_layout_iff)
open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks spans)
open Page.HeaderWire (readChunk_wire)

variable {l : Limits} {bytes : Bytes} {start : Nat} {gs : List Footer.RowGroup}

public theorem columnOK_iff {c : Footer.ColumnChunk} {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk}
    (orig : Original l bytes start c p) :
    columnOK l bytes start c = true ↔ Accounted c.metadata p.frames := by
  simp [columnOK, orig.1.1, readChunk_wire orig.1.2, framesOK, Accounted, and_assoc]

private theorem checks :
    groupsOK l bytes start gs = true ↔
      (∀ g ∈ gs, ∀ c ∈ g.columns, columnOK l bytes start c = true) ∧
      (∀ g ∈ gs, GroupTotals g) ∧ DisjointChunks start gs := by
  simp only [groupsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  have all : (∀ g ∈ gs, GroupTotals g ∧ ∀ c ∈ g.columns, columnOK l bytes start c = true) ↔
      (∀ g ∈ gs, ∀ c ∈ g.columns, columnOK l bytes start c = true) ∧ (∀ g ∈ gs, GroupTotals g) :=
    ⟨fun h => ⟨fun g hg => (h g hg).2, fun g hg => (h g hg).1⟩, fun h g hg => ⟨h.2 g hg, h.1 g hg⟩⟩
  rw [all, and_assoc]
  cases eq : spans start gs <;> simp [DisjointChunks, eq]

public theorem geometry
    (chains : ∀ g ∈ gs, ∀ c ∈ g.columns, ∃ p, Original l bytes start c p) :
    Geometry l bytes start gs ↔ groupsOK l bytes start gs = true := by
  rw [checks]
  constructor
  · rintro ⟨columns, rest⟩
    refine ⟨?_, rest⟩
    intro g hg c hc
    obtain ⟨p, orig⟩ := chains g hg c hc
    exact (columnOK_iff orig).mpr (columns g hg c hc p orig)
  · exact fun h => ⟨fun g hg c hc _ orig => (columnOK_iff orig).mp (h.1 g hg c hc), h.2⟩

public theorem certificate {n : Nat} (width : ∀ g ∈ gs, g.columns.length = n)
    (chains : ∀ g ∈ gs, ∀ c ∈ g.columns, ∃ p, Original l bytes start c p) :
    groupsOK l bytes start gs = true ↔ Certificate l bytes start gs := by
  have positions : (∀ g ∈ gs, ∀ c ∈ g.columns, columnOK l bytes start c = true) ↔
      (∀ g ∈ gs, ∀ (i : Fin n) c, g.columns[i.val]? = some c → columnOK l bytes start c = true) := by
    constructor
    · exact fun h g hg _ c hc => h g hg c (List.mem_of_getElem? hc)
    · intro h g hg c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact h g hg ⟨i, width g hg ▸ hi⟩ _ (List.getElem?_eq_getElem hi)
  rw [checks, positions, ordered_layout_iff bytes start (fun _ => l.column.framing)
    gs n (fun _ _ c => columnOK l bytes start c = true) width (by
      intro g hg i c hc
      obtain ⟨p, orig⟩ := chains g hg c (List.mem_of_getElem? hc)
      exact ⟨p, orig.1.1, readChunk_wire orig.1.2, columnOK_iff orig⟩)]
  constructor
  · rintro ⟨ps, groups, sep⟩
    refine ⟨ps, ?_, sep⟩
    apply List.forall₂_of_length_eq_of_get groups.length_eq
    intro j hj hk
    obtain ⟨totals, cols⟩ := groups.get hj hk
    refine ⟨totals, ?_⟩
    apply List.forall₂_of_length_eq_of_get cols.length_eq
    intro i hi hp
    obtain ⟨pos, run, acc⟩ := cols.get hi hp
    obtain ⟨p, orig⟩ := chains _ (List.getElem_mem hj) _ (List.getElem_mem hi)
    have same := Option.some.inj (pos.symm.trans orig.1.1)
    have read := readChunk_wire orig.1.2
    rw [← same, run] at read
    have frames := Except.ok.inj read
    refine ⟨?_, acc⟩
    unfold Original WholeFile.Ordered.V2SplitInt64.Layout.Original WholeFile.Ordered.Codec.V2Plain.Layout.Framed
    rw [same, frames]
    exact orig
  · rintro ⟨ps, groups, sep⟩
    refine ⟨ps, List.Forall₂.imp ?_ groups, sep⟩
    intro g xs pair
    exact ⟨pair.1, List.Forall₂.imp (fun _ _ h => ⟨h.1.1.1, readChunk_wire h.1.1.2, h.2⟩) pair.2⟩

variable {r : Root} (f : File l r)

private theorem width (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups) :
    g.columns.length = f.schema.width := by
  simpa [f.leaves] using congrArg List.length (f.valid.groups g hg).2.2.1

private theorem chains (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups)
    (c : Footer.ColumnChunk) (hc : c ∈ g.columns) :
    ∃ p, Original l f.bytes f.footer.start c p := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨_, pos, _, _, bounds, _, w⟩ :=
    f.chunk_at j (f.ordered.length_eq ▸ hj) ⟨i, width f _ (List.getElem_mem hj) ▸ hi⟩
  cases Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans pos)
  obtain ⟨p, orig, _⟩ := column bounds w
  exact ⟨p, orig⟩

public theorem check_groups :
    check l f.schema f.bytes = groupsOK l f.bytes f.footer.start f.metadata.rowGroups := by
  obtain ⟨s, opened, _, pos, md, bs, bound, _⟩ := f.read_columns
  simp [check, opened, bound, pos, md]

public theorem geometry_iff : f.Geometry ↔ check l f.schema f.bytes = true := by
  rw [check_groups]
  exact geometry (chains f)

public theorem layout_iff : check l f.schema f.bytes = true ↔ f.LocalLayout := by
  rw [check_groups]
  exact certificate (width f) (chains f)

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout
