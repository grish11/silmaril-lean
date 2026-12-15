module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Column
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Semantics.Relational.Table.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain (sequenceFin_complete)

public theorem bindLeaves_position {s : Snapshot.Checked} {schema : Schema} {bs : Bindings s schema}
    (bound : bindLeaves s schema = .ok bs) (i : Fin schema.width) :
    (bs i).columnOrdinal = i.val ∧
      (s.metadata.schema[i.val + 1]?).bind (·.typeLength) = some ((schema.kind i).2.width : Int) := by
  unfold bindLeaves at bound
  split at bound
  · cases bound
  have one := WholeFile.Ordered.sequenceFin_ok bound i
  cases read : FlatColumn.bindColumn s (selection (schema.kind i)) with
  | error e => simp [read, Except.mapError, bind, Except.bind] at one
  | ok b =>
    simp only [read, Except.mapError, bind, Except.bind] at one
    split at one
    · rename_i ok
      have same : b = bs i := Except.ok.inj one
      refine ⟨same ▸ ok.1, ?_⟩
      rw [← ok.1, b.leafAt]
      exact ok.2
    · cases one

variable {l : Limits} {r : Root} (f : File l r)

private theorem matched (src : Footer.Wire.Fixed.Source l.snapshot r) (schema : Schema)
    (leaves : src.metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i))) (i : Fin schema.width) :
    ByteStreamSplitPage.V2Fixed.Leaf (leaf (schema.kind i)) (schema.kind i).2.layout (schema.kind i).2.width := by
  have pos : src.metadata.schema.tail[i.val]? = some (leaf (schema.kind i)) := by simp [leaves]
  obtain ⟨layout, width, field⟩ := src.leaf_at pos
  have same : (schema.kind i).2.width = width := by
    apply (Footer.Wire.Fixed.width_at pos field _).mp
    rw [← List.getElem?_tail, pos]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, same ▸ field.positive, same ▸ field.bounded⟩

/-- Binding does not depend on any page. In particular it can succeed
on a file with a damaged later group. -/
private theorem openLeaves (src : Footer.Wire.Fixed.Source l.snapshot r) (schema : Schema)
    (leaves : src.metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i))) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot src.bytes = .ok s ∧
      s.bytes = src.bytes ∧ s.footer = src.footer ∧ s.metadata = src.metadata ∧
      ∃ bs, bindLeaves s schema = .ok bs ∧
        ∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (schema.kind i) := by
  obtain ⟨s, checked, bytes, footer, md, _, _, bindAt⟩ := src.open_bind (Failure := Error)
  have each (i : Fin schema.width) :
      ∃ b, FlatColumn.bindColumn s (selection (schema.kind i)) = .ok b ∧
        b.columnOrdinal = i.val ∧ b.leaf = leaf (schema.kind i) := by
    obtain ⟨b, ok, ord, orig, _⟩ := bindAt i.val _ _ _ (by simp [leaves]) (matched src schema leaves i)
    exact ⟨b, ok, ord, orig⟩
  choose bs ok ord orig using each
  refine ⟨s, checked, bytes, footer, md, bs, ?_, fun i => ⟨ord i, orig i⟩⟩
  have width : s.metadata.schema.tail.length = schema.width := by simp [md, leaves]
  obtain ⟨_, _, shape, _, _, _, _, pos, _⟩ := src.valid.schema
  have nonzero : schema.width ≠ 0 := by rw [← width, md, shape]; exact Nat.ne_of_gt pos
  simp only [bindLeaves, nonzero, width, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  apply sequenceFin_complete
  intro i
  simp [ok i, ord i, orig i, leaf, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem chunk_at (j : Nat) (hj : j < f.groups.length) (i : Fin f.schema.width) :
    let g := f.metadata.rowGroups[j]'(f.ordered.length_eq.symm ▸ hj)
    ∃ c, g.columns[i.val]? = some c ∧ c.metadata.pathInSchema = [(f.schema.kind i).1] ∧
      c.metadata.physicalType = .fixedLenByteArray ∧ Footer.ColumnBounds f.footer.start c ∧
      Footer.DataInterval f.footer.start c.metadata.dataPageOffset c.metadata.totalCompressedSize ∧
      Chunk l.column f.bytes (f.schema.kind i).2 g c.metadata (f.groups[j].values i) := by
  have h := f.ordered.length_eq.symm ▸ hj
  obtain ⟨_, _, cols⟩ := f.ordered.get h hj
  obtain ⟨c, loc, w⟩ := cols i
  change f.metadata.rowGroups[j].columns[i.val]? = some c at loc
  have pos : f.metadata.schema.tail[i.val]? = some (leaf (f.schema.kind i)) := by simp [f.leaves]
  obtain ⟨d, there, path, physical, fits⟩ := f.toSource.column_at (List.getElem?_eq_getElem h) pos
  cases Option.some.inj (loc.symm.trans there)
  exact ⟨c, loc, path, physical, fits, (w.toSplit.span fits).1, w⟩

public theorem columns :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧
        (∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (f.schema.kind i)) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumn (bs i) l.column policy (decodePage l.column (f.schema.kind i).2.layout) j =
            .ok (f.groups[j].values i) := by
  obtain ⟨s, checked, bytes, footer, md, bs, binds, orig⟩ := openLeaves f.toSource f.schema f.leaves
  refine ⟨s, checked, bytes, footer, md, bs, binds, orig, ?_⟩
  intro j hj i
  have h := f.ordered.length_eq.symm ▸ hj
  have found : s.groupAt j = some f.metadata.rowGroups[j] := by
    rw [(Snapshot.check_groups checked).2, md, List.getElem?_eq_getElem h]
  obtain ⟨c, loc, path, physical, fits, _, w⟩ := chunk_at f j hj i
  have field := matched f.toSource f.schema f.leaves i
  rw [← (orig i).2] at field
  rw [← (orig i).1] at loc
  exact (column (bs i) field found loc path physical (footer ▸ fits) (bytes ▸ w)).1

private theorem assemble {s : Snapshot.Checked} {schema : Schema} (bs : Bindings s schema)
    (j : Nat) (g : Footer.RowGroup) (cols : Scan.Columns schema Cell)
    (rows : cols.rowCount = g.numRows.toNat) (cells : cols.rowCount * schema.width ≤ l.maxGroupCells)
    (each : ∀ i, FlatColumn.readColumn (bs i) l.column policy (decodePage l.column (schema.kind i).2.layout) j = .ok (cols.values i)) :
    group l bs j g = .ok cols.toRows := by
  have seq := sequenceFin_complete (fun i => congrArg (Except.mapError Error.column) (each i))
  change _ = Except.ok (ε := Error) cols.values at seq
  simp only [group, ← rows, Nat.not_lt.mpr cells, ↓reduceIte, seq, bind, Except.bind,
    dite_eq_left cols.length_eq, pure, Except.pure]

private theorem through_eos {schema : Schema} {read : Nat → Except (Snapshot.Error Error) (Reader.RowGroup schema Cell)}
    {js : List Nat} {rs : List (Reader.RowGroup schema Cell)} (h : js.mapM read = .ok rs) :
    Reader.denoteGroups read js = (rs, .eos) := by
  have pairs := List.mapM_eq_ok_iff_forall₂.mp h
  clear h
  induction pairs with
  | nil => rfl
  | cons first _ ih => simp [Reader.denoteGroups, first, ih]

public theorem counts :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) := by
  have aux {gs : List Footer.RowGroup} {cs : List (Scan.Columns f.schema Cell)}
      (all : List.Forall₂ (GroupWire l f.bytes f.schema) gs cs) (nonneg : ∀ g ∈ gs, 0 ≤ g.numRows) :
      cs.map (·.rowCount) = gs.map (·.numRows.toNat) ∧
        (gs.map (·.numRows)).sum = ((cs.map AlignedColumns.toRows).flatten.length : Int) := by
    induction all with
    | nil => simp
    | @cons g c gs cs w _ ih =>
      obtain ⟨sizes, total⟩ := ih (fun t ht => nonneg t (.tail _ ht))
      have := nonneg g (by simp)
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, sizes, total,
        AlignedColumns.length_toRows, w.1, true_and]
      omega
  rw [f.valid.rows]
  exact aux f.ordered fun g mem => (f.valid.groups g mem).1

public theorem events :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ := by
  obtain ⟨s, checked, _, _, md, bs, binds, _, readsAt⟩ := columns f
  obtain ⟨size, lookup⟩ := Snapshot.check_groups checked
  rw [md] at size lookup
  have reads : (List.range s.groupCount).mapM (s.readGroup (fun _ => group l bs)) =
      .ok (f.groups.map AlignedColumns.toRows) := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_of_length_eq_of_get (by simp [size, f.ordered.length_eq])
    intro j _ hj
    simp only [List.get_eq_getElem, List.getElem_range, List.getElem_map]
    have hg : j < f.groups.length := by simpa using hj
    have hm := f.ordered.length_eq.symm ▸ hg
    obtain ⟨rows, cells, _⟩ := f.ordered.get hm hg
    exact (s.readGroup_ok_iff _ _ _).mpr ⟨_, (lookup j).trans (List.getElem?_eq_getElem hm),
      assemble bs j _ _ rows cells (readsAt j hg), (AlignedColumns.length_toRows _).trans rows⟩
  simp only [readAll, checked, binds]
  refine ⟨?_, s.collect_readAll_success _ _ reads⟩
  rw [Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, through_eos reads, List.map_map, Function.comp_def]

public theorem required (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (req : (f.schema.kind i).2.layout = .required)
    (v : Option Bytes) (hv : v ∈ g.values i) : v.isSome := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mem
  have group := f.ordered.get (f.ordered.length_eq.symm ▸ hn) hn
  obtain ⟨_, _, chunk⟩ := group.2.2 i
  obtain ⟨_, _, _, slots, _, eq⟩ := chunk.pages
  erw [eq] at hv
  obtain ⟨xs, page, hx⟩ := List.mem_flatten.mp hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem page
  exact List.all_eq_true.mp (required_mask (slots.get (slots.length_eq.symm ▸ hj) hj) req) v hx

public theorem cell_width (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (v : Bytes) (hv : some v ∈ g.values i) :
    v.length = (f.schema.kind i).2.width := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mem
  have group := f.ordered.get (f.ordered.length_eq.symm ▸ hn) hn
  obtain ⟨_, _, chunk⟩ := group.2.2 i
  obtain ⟨_, _, _, slots, _, eq⟩ := chunk.pages
  erw [eq] at hv
  obtain ⟨xs, page, hx⟩ := List.mem_flatten.mp hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem page
  exact (slots.get (slots.length_eq.symm ▸ hj) hj).cell_width hx

public theorem empty :
    (readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨[], .eos⟩⟩ ↔ f.metadata.rowGroups = []) ∧
    (f.denote.rows = [] ↔ f.metadata.numRows = 0) := by
  rw [(events f).1, (counts f).2]
  have size := f.ordered.length_eq
  simp [← List.length_eq_zero_iff, size]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
