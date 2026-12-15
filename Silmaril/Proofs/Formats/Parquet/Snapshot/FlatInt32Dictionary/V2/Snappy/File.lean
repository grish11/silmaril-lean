module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Defs
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Source.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Group
import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.FlatScan.RoundTrip.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.File
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary
open Snapshot.FlatInt32Dictionary.V2 (Rows schemaElements)
open DictionaryChunk.V2.Snappy.Scanner (Budget)

variable {l : Limits} {cap : Budget} (f : V2.Snappy.File l)

private theorem shape : 0 < f.fields.length ∧ (f.fields.map (·.name)).Nodup := by
  obtain ⟨_, leaves, eq, _, _, _, _, pos, names, _⟩ := f.valid.schema
  have same := congrArg List.tail (eq.symm.trans f.shape)
  simp only [schemaElements, List.tail_cons] at same
  subst leaves
  simpa [List.map_map, Function.comp_def] using And.intro pos names

private theorem flat (fits : f.Fits cap) :
    FlatScan.flatSchema (ε := Unit) l.plain.groups f.metadata.schema = .ok f.fields := by
  rw [f.shape]
  exact FlatScan.flatSchema_of_fields f.root f.fields fits.columns (shape f).2

public theorem counts :
    f.parts.map List.length = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.parts.flatten.length : Int) := by
  have aux {gs : List Footer.RowGroup} {ps : List (Rows f.fields)}
      (all : List.Forall₂ (V2.Snappy.GroupWire l f.bytes f.footer.start f.fields) gs ps)
      (nonneg : ∀ g ∈ gs, 0 ≤ g.numRows) :
      ps.map List.length = gs.map (·.numRows.toNat) ∧
        (gs.map (·.numRows)).sum = (ps.flatten.length : Int) := by
    induction all with
    | nil => simp
    | @cons g rs gs ps w _ ih =>
      obtain ⟨sizes, sum⟩ := ih (fun t ht => nonneg t (.tail _ ht))
      have := nonneg g (by simp)
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, sizes, sum,
        rowCount w (shape f).1, true_and]
      omega
  rw [f.valid.rows]
  exact aux f.ordered fun g mem => (f.valid.groups g mem).1

public theorem source (fits : f.Fits cap) :
    let decode := V2.Snappy.decodeGroup l cap f.fields
    ∃ sn, Snapshot.check (Failure := V2.Snappy.Error) l.plain.snapshot f.bytes = .ok sn ∧
      sn.bytes = f.bytes ∧ sn.footer = f.footer ∧ sn.metadata = f.metadata ∧
      V2.Snappy.openFile l f.bytes = .ok (sn, f.fields) ∧
      (List.range sn.groupCount).mapM (sn.readGroup decode) = .ok f.parts := by
  obtain ⟨sn, checked, bytes, footer, metadata⟩ :=
    Snapshot.check_flat_int32_wire (Failure := V2.Snappy.Error) f.framed f.wire f.valid
  refine ⟨sn, checked, bytes, footer, metadata, ?_, ?_⟩
  · have total : 0 ≤ f.metadata.numRows := by rw [(counts f).2]; omega
    simp [V2.Snappy.openFile, Nat.not_lt.mpr fits.bytes, checked, metadata, flat f fits,
      Nat.not_lt.mpr fits.groups, Nat.not_lt.mpr fits.rows, Nat.not_lt.mpr fits.cells, Int.not_lt.mpr total,
      Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨count, at_⟩ := Snapshot.check_groups checked
  rw [metadata] at count at_
  apply List.mapM_eq_ok_iff_forall₂.mpr
  apply List.forall₂_of_length_eq_of_get (by simp [count, f.ordered.length_eq])
  intro i _ hi
  simp only [List.get_eq_getElem, List.getElem_range]
  have gi := f.ordered.length_eq.symm ▸ hi
  let g := f.metadata.rowGroups[i]
  have mem : g ∈ f.metadata.rowGroups := List.getElem_mem gi
  have found : sn.groupAt i = some g := (at_ i).trans (List.getElem?_eq_getElem gi)
  obtain ⟨nonneg, _, paths, _⟩ := f.valid.groups g mem
  have arity : f.fields.length = g.columns.length := by
    simpa [f.shape, schemaElements] using (congrArg List.length paths).symm
  obtain ⟨size, cells⟩ := fits.group g mem
  have w : V2.Snappy.GroupWire l sn.bytes sn.footer.start f.fields g f.parts[i] := by
    rw [bytes, footer]
    exact f.ordered.get gi hi
  obtain ⟨rows, decoded⟩ := group i w (shape f).1 arity nonneg size cells (fits.chunks g mem)
  exact (sn.readGroup_ok_iff _ _ _).mpr ⟨g, found, decoded, rows⟩

private theorem denote {fields : List FlatScan.Field} {read : Nat → Except (Snapshot.Error V2.Snappy.Error) (Rows fields)}
    {is : List Nat} {parts : List (Rows fields)} (reads : is.mapM read = .ok parts) :
    Reader.denoteGroups read is = (parts, .eos) := by
  have pairs := List.mapM_eq_ok_iff_forall₂.mp reads
  clear reads
  induction pairs with
  | nil => rfl
  | cons first _ ih => simp [Reader.denoteGroups, first, ih]

public theorem events (fits : f.Fits cap) :
    V2.Snappy.readAll l cap f.bytes =
      .ok ⟨ToIpc.schema f.fields, ⟨f.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (V2.Snappy.readAll l cap f.bytes).collect = .ok ⟨f.denote, .eos⟩ := by
  obtain ⟨sn, _, _, _, _, opened, groups⟩ := source f fits
  simp only [V2.Snappy.readAll, opened]
  refine ⟨?_, sn.collect_readAll_success _ _ groups⟩
  rw [Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, denote groups]

open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks)

/-- The column declarations are already in the wire. Only group totals and
separation remain in the general ordered layout criterion. -/
public theorem layout_iff :
    ((∀ g ∈ f.metadata.rowGroups, GroupTotals g) ∧ DisjointChunks f.footer.start f.metadata.rowGroups) ↔
      f.LayoutRead := by
  have width (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups) :
      g.columns.length = f.fields.length := by
    simpa [f.shape, schemaElements] using congrArg List.length (f.valid.groups g hg).2.2.1
  have eq := Layout.ordered_layout_iff f.bytes f.footer.start (fun _ => l.dictionary.page)
    f.metadata.rowGroups f.fields.length (fun _ _ _ => True) width (by
      intro g hg i c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      obtain ⟨_, span, d, bs, loc, wire, decl, _⟩ := f.ordered.get hj (f.ordered.length_eq ▸ hj) i
      cases Option.some.inj (loc.symm.trans hc)
      exact ⟨⟨span, d.frame :: bs.map DictionaryChunk.V2.Snappy.Data.frame⟩, wire.framed.1,
        wire.framed.2.1, fun _ => wire.declared_iff.mp decl, fun _ => True.intro⟩)
  exact ⟨fun h => eq.mp ⟨fun _ _ _ _ _ => True.intro, h⟩, fun h => (eq.mpr h).2⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy
