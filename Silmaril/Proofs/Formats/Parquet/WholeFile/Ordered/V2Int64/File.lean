module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Column
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Open.Thms
import Silmaril.Formats.Parquet.Snapshot.Footer.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Semantics.Relational.Table.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain (sequenceFin_complete)

namespace Compatible

variable {l : Limits} (f : Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.File l)

private def bindingAt {s : Snapshot.Checked} (md : s.metadata = f.metadata) : Bindings s f.schema :=
  fun i => ⟨i.val, leaf (f.schema.kind i), by rw [md, ← List.getElem?_tail]; simp [f.leaves], rfl, rfl, rfl⟩

private theorem bound {s : Snapshot.Checked} (md : s.metadata = f.metadata) :
    bindLeaves s f.schema = .ok (bindingAt f md) := by
  obtain ⟨root, leaves, shape, _, _, _, arity, pos, names, typed⟩ := f.valid.schema
  have flat : FlatProjection.Events.FlatSchema s.metadata.schema := by
    refine ⟨root, leaves, by rw [md, shape], arity, names, ?_⟩
    intro e he
    obtain ⟨t, rest⟩ := typed e he
    exact ⟨by simp [t], rest⟩
  have width : s.metadata.schema.tail.length = f.schema.width := by simp [md, f.leaves]
  have nonzero : f.schema.width ≠ 0 := by rw [← width, md, shape]; exact Nat.ne_of_gt pos
  simp only [bindLeaves, nonzero, width, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  apply sequenceFin_complete
  intro i
  have b := FlatProjection.Events.bindColumn_complete flat (bindingAt f md i)
  simp [b, show (bindingAt f md i).columnOrdinal = i.val from rfl, Except.mapError, bind, Except.bind,
    pure, Except.pure]

public theorem source :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧ (∀ i, (bs i).columnOrdinal = i.val) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumn (bs i) l.column policy (decode l (f.schema.kind i).2) j =
            .ok (f.groups[j].values i) := by
  obtain ⟨s, checked, bytes, footer, md⟩ :=
    Snapshot.check_flat_typed (Failure := Error) f.framed (Footer.Wire.Compatible.readMetadataPrefix f.wire) f.valid
  refine ⟨s, checked, bytes, footer, md, bindingAt f md, bound f md, fun _ => rfl, ?_⟩
  intro j hj i
  have h := f.ordered.length_eq.symm ▸ hj
  have found : s.groupAt j = some f.metadata.rowGroups[j] := by
    rw [(Snapshot.check_groups checked).2, md, List.getElem?_eq_getElem h]
  obtain ⟨count, _, cols⟩ := f.ordered.get h hj
  obtain ⟨c, loc, w⟩ := cols i
  change f.metadata.rowGroups[j].columns[i.val]? = some c at loc
  obtain ⟨_, _, paths, bounds⟩ := f.valid.groups _ (List.getElem_mem h)
  have pos : f.metadata.schema.tail[i.val]? = some (leaf (f.schema.kind i)) := by simp [f.leaves]
  have pair := congrArg (fun xs => xs[i.val]?) paths
  simp only [List.getElem?_map, loc, pos, Option.map_some, Option.some.injEq, Prod.mk.injEq] at pair
  exact column (bindingAt f md i) found loc pair.1 pair.2
    (footer ▸ bounds c (List.mem_of_getElem? loc)) (bytes ▸ w) ((f.groups[j].length_eq i).trans count)

private theorem assemble {s : Snapshot.Checked} {schema : Schema} (bs : Bindings s schema)
    (j : Nat) (g : Footer.RowGroup) (cols : Scan.Columns schema Cell)
    (rows : cols.rowCount = g.numRows.toNat) (cells : cols.rowCount * schema.width ≤ l.maxGroupCells)
    (each : ∀ i, FlatColumn.readColumn (bs i) l.column policy (decode l (schema.kind i).2) j = .ok (cols.values i)) :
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
  obtain ⟨s, checked, _, _, md, bs, binds, _, columns⟩ := source f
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
      assemble bs j _ _ rows cells (columns j hg), (AlignedColumns.length_toRows _).trans rows⟩
  simp only [readAll, checked, binds]
  refine ⟨?_, s.collect_readAll_success _ _ reads⟩
  rw [Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, through_eos reads, List.map_map, Function.comp_def]

end Compatible

variable {l : Limits} (f : File l)

public theorem source :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧ (∀ i, (bs i).columnOrdinal = i.val) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumn (bs i) l.column policy (decode l (f.schema.kind i).2) j =
            .ok (f.groups[j].values i) :=
  Compatible.source (Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.ofStrict f)

public theorem counts :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) :=
  Compatible.counts (Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.ofStrict f)

public theorem events :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Compatible.events (Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.ofStrict f)

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64
