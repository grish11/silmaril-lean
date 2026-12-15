module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Column
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Ordered.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted ordered_layout_iff)
open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks spans)
open Page.HeaderWire (readChunk_wire)
open WholeFile.Ordered.V2Float.Layout (groupOK)

open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {l : Limits} {r : Root} (f : File l r)

private abbrev decl (g : Footer.RowGroup) (i : Fin f.schema.width) (c : Footer.ColumnChunk) :=
  Declared (f.schema.kind i).2.layout g.numRows.toNat c.metadata

private theorem width (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups) :
    g.columns.length = f.schema.width := by
  simpa [f.leaves] using congrArg List.length (f.valid.groups g hg).2.2.1

private theorem atColumn (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups)
    (i : Fin f.schema.width) (c : Footer.ColumnChunk) (loc : g.columns[i.val]? = some c) :
    ∃ p, Original l f.bytes f.footer.start c p ∧ p.span = dataSpan c.metadata ∧ (decl f g i c ↔ Accounted c.metadata p.frames) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have k := f.ordered.length_eq ▸ hj
  obtain ⟨_, at_, _, _, bounds, _, w⟩ := f.chunk_at j k i
  cases Option.some.inj (loc.symm.trans at_)
  obtain ⟨p, original, atSpan, _, _, _, _, eq⟩ := column bounds w
  exact ⟨p, original, atSpan, eq⟩

public theorem group_totals (geo : f.Geometry) {j : Nat} (hj : j < f.metadata.rowGroups.length) :
    let g := f.metadata.rowGroups[j]
    let batch := f.groups[j]'(f.ordered.length_eq ▸ hj)
    ∃ parts : Fin f.schema.width → WholeFile.Ordered.Codec.V2Plain.Layout.Chunk,
      let total := (List.ofFn fun i =>
        (↑(headers (parts i).frames + definitions (parts i).frames +
          (f.schema.kind i).2.width * ((batch.values i).filterMap id).length) : Int)).sum
      (∀ i, (f.metadata.schema[i.val + 1]?).bind (·.typeLength) = some ((f.schema.kind i).2.width : Int) ∧
        ∃ c, g.columns[i.val]? = some c ∧ Original l f.bytes f.footer.start c (parts i) ∧
          Accounted c.metadata (parts i).frames) ∧
      g.totalByteSize = total ∧ (g.totalCompressedSize = none ∨ g.totalCompressedSize = some total) := by
  let g := f.metadata.rowGroups[j]
  let batch := f.groups[j]'(f.ordered.length_eq ▸ hj)
  have mem : g ∈ f.metadata.rowGroups := List.getElem_mem hj
  have len := width f g mem
  let c (i : Fin f.schema.width) := g.columns[i.val]'(len.symm ▸ i.isLt)
  have pos (i : Fin f.schema.width) : g.columns[i.val]? = some (c i) :=
    List.getElem?_eq_getElem _
  choose parts orig _ _ using fun i => atColumn f g mem i (c i) (pos i)
  let size (i : Fin f.schema.width) : Int :=
    ↑(headers (parts i).frames + definitions (parts i).frames +
      (f.schema.kind i).2.width * ((batch.values i).filterMap id).length)
  have sizes (i : Fin f.schema.width) := column_totals f geo hj i (pos i) (orig i)
  have mapped (get : Footer.ColumnChunk → Int) (each : ∀ i, get (c i) = size i) :
      g.columns.map get = List.ofFn size := by
    apply List.ext_getElem (by simp [len])
    intro n h k
    simp only [List.getElem_map, List.getElem_ofFn]
    exact each ⟨n, by simpa using k⟩
  refine ⟨parts, ?_, ?_⟩
  · intro i
    refine ⟨?_, c i, pos i, orig i, (sizes i).1⟩
    rw [← List.getElem?_tail, f.leaves]
    simp [leaf]
  · have sums := geo.2.1 g mem
    unfold GroupTotals at sums
    rw [mapped _ (fun i => (sizes i).2.2), mapped _ (fun i => (sizes i).2.1)] at sums
    exact sums

private theorem group_iff (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups) :
    groupOK (layouts f.schema) g = true ↔
      (∀ i c, g.columns[i.val]? = some c → decl f g i c) ∧ GroupTotals g := by
  let (layout : FlatColumn.Layout) (n : Nat) (m : Footer.ColumnMetadata) : Decidable (Declared layout n m) := by
    unfold Declared Covers
    infer_instance
  simp only [groupOK, layouts, Bool.and_eq_true, beq_iff_eq, width f g hg, true_and, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · rintro ⟨totals, cols⟩
    refine ⟨?_, totals⟩
    intro i c loc
    have h := cols i
    rw [loc] at h
    exact of_decide_eq_true h
  · rintro ⟨cols, totals⟩
    refine ⟨totals, fun i => ?_⟩
    have h : i.val < g.columns.length := (width f g hg).symm ▸ i.isLt
    rw [List.getElem?_eq_getElem h]
    exact decide_eq_true (cols i _ (List.getElem?_eq_getElem h))

private theorem footer_iff :
    footerOK f.schema f.footer.start f.metadata.rowGroups = true ↔
      (∀ g ∈ f.metadata.rowGroups, ∀ i c, g.columns[i.val]? = some c → decl f g i c) ∧
      (∀ g ∈ f.metadata.rowGroups, GroupTotals g) ∧ DisjointChunks f.footer.start f.metadata.rowGroups := by
  simp only [footerOK, WholeFile.Ordered.V2Float.Layout.footerOK, Bool.and_eq_true, List.all_eq_true]
  have all : (∀ g ∈ f.metadata.rowGroups, groupOK (layouts f.schema) g = true) ↔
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
  have tags (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups)
      (i : Fin f.schema.width) (c : Footer.ColumnChunk) (loc : g.columns[i.val]? = some c) :
      Covers (f.schema.kind i).2.layout g.numRows.toNat c.metadata.encodings := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨_, at_, _, _, _, _, w⟩ := f.chunk_at j (f.ordered.length_eq ▸ hj) i
    cases Option.some.inj (loc.symm.trans at_)
    exact covered w
  simp only [File.Geometry, DisjointChunks, spans_eq f, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨sizes, rest⟩
    exact ⟨fun g hg i c h => ⟨tags g hg i c h, sizes g hg i c h⟩, rest⟩
  · rintro ⟨full, rest⟩
    exact ⟨fun g hg i c h => (full g hg i c h).2, rest⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout
