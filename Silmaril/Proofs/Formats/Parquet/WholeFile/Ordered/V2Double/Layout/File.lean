module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Column
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted ordered_layout_iff)
open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks spans)
open Page.HeaderWire (readChunk_wire)

open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {l : Limits} {r : Root} (f : File l r)

private abbrev decl (g : Footer.RowGroup) (i : Fin f.schema.width) (c : Footer.ColumnChunk) :=
  Declared (f.schema.kind i).2 g.numRows.toNat c.metadata

private theorem width (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups) :
    g.columns.length = f.schema.width := by
  simpa [f.leaves] using congrArg List.length (f.valid.groups g hg).2.2.1

private theorem atColumn (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups)
    (i : Fin f.schema.width) (c : Footer.ColumnChunk) (loc : g.columns[i.val]? = some c) :
    ∃ p, Original l f.bytes f.footer.start c p ∧ p.span = dataSpan c.metadata ∧ (decl f g i c ↔ Accounted c.metadata p.frames) := by
  have bounds := (f.valid.groups g hg).2.2.2 c (List.mem_of_getElem? loc)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have k := f.ordered.length_eq ▸ hj
  obtain ⟨_, _, cols⟩ := f.ordered.get hj k
  obtain ⟨_, at_, w⟩ := cols i
  cases Option.some.inj (loc.symm.trans at_)
  obtain ⟨p, original, atSpan, _, _, _, _, eq⟩ := column bounds w
  exact ⟨p, original, atSpan, eq⟩

private theorem group_iff (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups) :
    groupOK f.schema g = true ↔
      (∀ i c, g.columns[i.val]? = some c → decl f g i c) ∧ GroupTotals g := by
  simp only [groupOK, Bool.and_eq_true, beq_iff_eq, width f g hg, true_and, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · rintro ⟨totals, cols⟩
    refine ⟨?_, totals⟩
    intro i c loc
    simpa only [loc, decide_eq_true_eq] using cols i
  · rintro ⟨cols, totals⟩
    refine ⟨totals, fun i => ?_⟩
    have h : i.val < g.columns.length := (width f g hg).symm ▸ i.isLt
    rw [List.getElem?_eq_getElem h]
    simpa only [decide_eq_true_eq] using cols i _ (List.getElem?_eq_getElem h)

private theorem footer_iff :
    footerOK f.schema f.footer.start f.metadata.rowGroups = true ↔
      (∀ g ∈ f.metadata.rowGroups, ∀ i c, g.columns[i.val]? = some c → decl f g i c) ∧
      (∀ g ∈ f.metadata.rowGroups, GroupTotals g) ∧ DisjointChunks f.footer.start f.metadata.rowGroups := by
  simp only [footerOK, Bool.and_eq_true, List.all_eq_true]
  have all : (∀ g ∈ f.metadata.rowGroups, groupOK f.schema g = true) ↔
      (∀ g ∈ f.metadata.rowGroups, ∀ i c, g.columns[i.val]? = some c → decl f g i c) ∧
      (∀ g ∈ f.metadata.rowGroups, GroupTotals g) := by
    constructor
    · intro ok
      exact ⟨fun g hg => ((group_iff f g hg).mp (ok g hg)).1,
        fun g hg => ((group_iff f g hg).mp (ok g hg)).2⟩
    · exact fun h g hg => (group_iff f g hg).mpr ⟨h.1 g hg, h.2 g hg⟩
  rw [all, and_assoc]
  cases h : spans f.footer.start f.metadata.rowGroups <;> simp [DisjointChunks, h]

public theorem check_footer :
    check l f.schema f.bytes = footerOK f.schema f.footer.start f.metadata.rowGroups := by
  obtain ⟨s, opened, _, pos, md, bs, bound, _⟩ := f.read_columns
  simp [check, opened, bound, pos, md]

public theorem layout_iff : check l f.schema f.bytes = true ↔ f.LocalLayout := by
  rw [check_footer f, footer_iff f, ordered_layout_iff f.bytes f.footer.start (fun _ => l.column.framing)
    f.metadata.rowGroups f.schema.width (decl f) (width f) (by
      intro g hg i c hc
      obtain ⟨p, orig, _, eq⟩ := atColumn f g hg i c hc
      exact ⟨p, orig.1.1, readChunk_wire orig.1.2, eq⟩)]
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
    have mem := List.getElem_mem hj
    obtain ⟨p, orig, _⟩ := atColumn f _ mem ⟨i, width f _ mem ▸ hi⟩ _ (List.getElem?_eq_getElem hi)
    have same := Option.some.inj (pos.symm.trans orig.1.1)
    have read := readChunk_wire orig.1.2
    rw [← same, run] at read
    have frames := Except.ok.inj read
    refine ⟨?_, acc⟩
    unfold Original WholeFile.Ordered.Codec.V2Plain.Layout.Framed
    rw [same, frames]
    exact orig
  · rintro ⟨ps, groups, sep⟩
    refine ⟨ps, List.Forall₂.imp ?_ groups, sep⟩
    intro g xs pair
    exact ⟨pair.1, List.Forall₂.imp (fun _ _ h => ⟨h.1.1.1, readChunk_wire h.1.1.2, h.2⟩) pair.2⟩

private theorem spans_eq :
    spans f.footer.start f.metadata.rowGroups =
      some ((f.metadata.rowGroups.flatMap (·.columns)).map fun c => dataSpan c.metadata) := by
  have aux (xs : List Footer.ColumnChunk) (mem : xs ⊆ f.metadata.rowGroups.flatMap (·.columns)) :
      xs.mapM (fun c => Page.columnSpan f.footer.start c.metadata) =
        some (xs.map fun c => dataSpan c.metadata) := by
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp (mem List.mem_cons_self)
      obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hc
      obtain ⟨p, orig, pos, _⟩ := atColumn f g hg ⟨i, width f g hg ▸ hi⟩ c (by simp [hi, eq])
      simp [orig.1.1, pos, ih (fun _ h => mem (.tail _ h))]
  exact aux _ (fun _ h => h)

public theorem geometry_iff : f.Geometry ↔ check l f.schema f.bytes = true := by
  rw [check_footer, footer_iff]
  simp [File.Geometry, DisjointChunks, spans_eq f, decl]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Layout
