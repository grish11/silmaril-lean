module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Defs
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Source.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Group
import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.FlatScan.RoundTrip.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.File
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Source.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Column
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary
open Snapshot.FlatInt32Dictionary.V2 (Rows schemaElements)
open DictionaryChunk.V2.Snappy.Scanner (Budget)

variable {l : Limits} {cap : Budget} (f : V2.Codec.WithPlain.File l)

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
      (all : List.Forall₂ (V2.Codec.WithPlain.GroupWire l f.bytes f.footer.start f.fields) gs ps)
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
    let decode := V2.Codec.WithPlain.decodeGroup l cap f.fields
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
  have w : V2.Codec.WithPlain.GroupWire l sn.bytes sn.footer.start f.fields g f.parts[i] := by
    rw [bytes, footer]
    exact f.ordered.get gi hi
  obtain ⟨rows, decoded⟩ := group i w (shape f).1 arity nonneg size cells (fits.chunks g mem)
  exact (sn.readGroup_ok_iff _ _ _).mpr ⟨g, found, decoded, rows⟩

private theorem appendGroups {fs : List FlatScan.Field}
    {read : Nat → Except (Snapshot.Error V2.Codec.WithPlain.Error) (Rows fs)}
    {before : List Nat} {parts : List (Rows fs)} (earlier : before.mapM read = .ok parts) (after : List Nat) :
    Reader.denoteGroups read (before ++ after) =
      (parts ++ (Reader.denoteGroups read after).1, (Reader.denoteGroups read after).2) := by
  have pairs := List.mapM_eq_ok_iff_forall₂.mp earlier
  clear earlier
  induction pairs with
  | nil => simp
  | cons head _ ih => simp [Reader.denoteGroups, head, ih]

public theorem events (fits : f.Fits cap) :
    V2.Codec.WithPlain.readAll l cap f.bytes =
      .ok ⟨ToIpc.schema f.fields, ⟨f.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (V2.Codec.WithPlain.readAll l cap f.bytes).collect = .ok ⟨f.denote, .eos⟩ := by
  obtain ⟨sn, _, _, _, _, opened, groups⟩ := source f fits
  simp only [V2.Codec.WithPlain.readAll, opened]
  refine ⟨?_, sn.collect_readAll_success _ _ groups⟩
  rw [Snapshot.Checked.readAll, Reader.readAll_opened]
  have eos := appendGroups groups []
  simp only [List.append_nil, Reader.denoteGroups] at eos
  simp [Snapshot.Checked.source, eos]

private abbrev DeclaredAt (g : Footer.RowGroup) (i : Fin f.fields.length) (c : Footer.ColumnChunk) : Prop :=
  ∀ u : V2.Mixed.Chunk, u.Wire l f.bytes f.footer.start f.fields[i.val] g.numRows.toNat c.metadata →
    V2.Mixed.Layout.Declared f.fields[i.val].layout g.numRows.toNat u c.metadata

public theorem layout_iff : f.LocalLayout ↔ f.LayoutRead := by
  have width (g : Footer.RowGroup) (hg : g ∈ f.metadata.rowGroups) :
      g.columns.length = f.fields.length := by
    simpa [f.shape, schemaElements] using congrArg List.length (f.valid.groups g hg).2.2.1
  have eq := Layout.ordered_layout_iff f.bytes f.footer.start (V2.Mixed.Layout.framing l)
    f.metadata.rowGroups f.fields.length (DeclaredAt f) width (by
      intro g hg i c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      obtain ⟨_, chunk, loc, wire, _⟩ := f.ordered.get hj (f.ordered.length_eq ▸ hj) i
      cases Option.some.inj (loc.symm.trans hc)
      obtain ⟨_, _, _, pos, run, _⟩ := frames wire
      exact ⟨⟨chunk.span, chunk.frames⟩, pos, run, declared wire⟩)
  exact ⟨fun h => eq.mp ⟨h.columns, h.groups, h.separate⟩,
    fun h => let ⟨cs, gs, sep⟩ := eq.mpr h; ⟨cs, gs, sep⟩⟩

public theorem first_error {s : Bytes} {sn : Snapshot.Checked} {fs : List FlatScan.Field}
    {before after : List Nat} {i : Nat} {parts : List (Rows fs)} {e : Snapshot.Error V2.Codec.WithPlain.Error}
    (opened : V2.Snappy.openFile l s = .ok (sn, fs))
    (split : List.range sn.groupCount = before ++ i :: after)
    (earlier : before.mapM (sn.readGroup (V2.Codec.WithPlain.decodeGroup l cap fs)) = .ok parts)
    (failed : sn.readGroup (V2.Codec.WithPlain.decodeGroup l cap fs) i = .error e) :
    V2.Codec.WithPlain.readAll l cap s = .ok ⟨ToIpc.schema fs, ⟨parts.map AlignedColumns.ofRows, .readError e⟩⟩ := by
  simp only [V2.Codec.WithPlain.readAll, opened, Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, split, appendGroups earlier, Reader.denoteGroups, failed]

public theorem readAll_prior_eos (previous : V2.Codec.File l) (fits : previous.Fits cap) :
    V2.Codec.WithPlain.readAll l cap previous.bytes =
      .ok ⟨ToIpc.schema previous.fields, ⟨previous.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (V2.Codec.WithPlain.readAll l cap previous.bytes).collect = .ok ⟨previous.denote, .eos⟩ := by
  have ordered : List.Forall₂ (V2.Codec.WithPlain.GroupWire l previous.bytes previous.footer.start previous.fields)
      previous.metadata.rowGroups previous.parts := by
    apply List.forall₂_of_length_eq_of_get previous.ordered.length_eq
    intro k hg hp i
    obtain ⟨c, u, found, w, slots⟩ := previous.ordered.get hg hp i
    exact ⟨c, .prior u, found, w, slots⟩
  let file : V2.Codec.WithPlain.File l :=
    ⟨previous.bytes, previous.footer, previous.metadata, previous.framed, previous.wire, previous.valid,
     previous.root, previous.fields, previous.shape, previous.parts, ordered⟩
  exact events file ⟨fits.bytes, fits.columns, fits.groups, fits.rows, fits.cells, fits.group, fits.chunks⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
