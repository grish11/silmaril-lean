module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Column
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Thms
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Thms
import Silmaril.Formats.Parquet.FlatScan.RoundTrip.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary
open Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2

variable {l : Limits} {s : Bytes} {start : Nat} {fs : List FlatScan.Field}
  {g : Footer.RowGroup} {rs : Rows fs}

namespace Fallback

public theorem of_indexed (w : GroupWire l s start fs g rs) :
    V2.Fallback.GroupWire l s start fs g rs := by
  intro i
  obtain ⟨c, span, d, bs, loc, wire, slots⟩ := w i
  refine ⟨c, span, d, _, loc, DictionaryChunk.V2.Fallback.of_indexed wire, ?_⟩
  rw [List.flatMap_map]
  exact slots

end Fallback

namespace Mixed

public theorem of_dictionary (w : V2.Fallback.GroupWire l s start fs g rs) :
    V2.Mixed.GroupWire l s start fs g rs := by
  intro i
  obtain ⟨c, span, d, bs, loc, wire, slots⟩ := w i
  exact ⟨c, .dictionary span d bs, loc, wire, slots⟩

public theorem rowCount (w : V2.Mixed.GroupWire l s start fs g rs) (pos : 0 < fs.length) :
    rs.length = g.numRows.toNat := by
  obtain ⟨_, _, _, col, eq⟩ := w ⟨0, pos⟩
  simpa using (congrArg List.length eq).trans (frames col).2.2.2.2

private def cells (rs : Rows fs) {n : Nat} (count : rs.length = n) (i : Fin fs.length) :
    FlatScan.ColumnValues n := ⟨(rs.map (· i)).toArray, by simp [count]⟩

private theorem column (w : V2.Mixed.GroupWire l s start fs g rs) (count : rs.length = g.numRows.toNat)
    (i : Fin fs.length) (c : Footer.ColumnChunk) (at_ : g.columns[i.val]? = some c) :
    Internal.readColumn l s start fs[i.val] g.numRows.toNat c = .ok (cells rs count i) := by
  obtain ⟨_, _, found, wire, eq⟩ := w i
  cases Option.some.inj (found.symm.trans at_)
  obtain ⟨⟨arr, h⟩, read, slots⟩ := readColumn wire
  have same : arr = (rs.map (· i)).toArray := by
    simpa using congrArg List.toArray (slots.trans eq.symm)
  subst arr
  exact read

-- After each zip, the accumulator contains the prefix of each row in reverse order.
private theorem fold_columns {n : Nat} (rs : List (Fin n → Option Int32)) (is : List (Fin n))
    (acc : (Fin n → Option Int32) → List (Option Int32)) :
    (is.map fun i => rs.map (· i)).foldl (List.zipWith fun row cell => cell :: row) (rs.map acc) =
      rs.map fun row => is.reverse.map row ++ acc row := by
  induction is generalizing acc with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.foldl_cons, List.zipWith_map, List.zipWith_self]
    rw [ih]
    simp [List.reverse_cons, List.map_append]

private theorem rows (rs : Rows fs) {n : Nat} (count : rs.length = n) :
    (FlatScan.Batch.mk n (List.ofFn fun i => (fs[i.val], cells rs count i))).rows =
      rs.map List.ofFn := by
  rw [FlatScan.rows_eq_fold]
  simp only [List.map_ofFn, Function.comp_def, cells]
  change List (Fin fs.length → Option Int32) at rs
  change rs.length = n at count
  change ((List.ofFn fun i : Fin fs.length => rs.map (· i)).foldl
    (List.zipWith fun row cell => cell :: row) (List.replicate n [])).map List.reverse = rs.map List.ofFn
  rw [show List.ofFn (fun i : Fin fs.length => rs.map (· i)) =
    (List.ofFn id).map (fun i => rs.map (· i)) by rw [List.map_ofFn]; rfl]
  rw [← count, ← List.map_const', fold_columns]
  simp [List.map_map, Function.comp_def, List.map_ofFn]

private theorem typed (rs : Rows fs) :
    (rs.map List.ofFn).mapM (Internal.typedRow (ToIpc.schema fs)) = .ok rs := by
  apply List.mapM_eq_ok_iff_forall₂.mpr
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro j _ hj
  simp [Internal.typedRow]

public theorem group (w : V2.Mixed.GroupWire l s start fs g rs) (pos : 0 < fs.length)
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells) :
    rs.length = g.numRows.toNat ∧
      ∃ batch, Internal.scanGroup l s start fs g = .ok batch ∧
        batch.columns.map Prod.fst = fs ∧ batch.rows = rs.map List.ofFn ∧
        batch.rows.mapM (Internal.typedRow (ToIpc.schema fs)) = .ok rs := by
  have count := rowCount w pos
  let cols := List.ofFn fun i : Fin fs.length => (fs[i.val], cells rs count i)
  have reads : (fs.zip g.columns).zipIdx.mapM
      (fun item => Internal.readField l s start g.numRows.toNat item) = .ok cols := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_of_length_eq_of_get (by simp [cols, arity])
    intro i _ hi
    have fi : i < fs.length := by simpa [cols] using hi
    have ci : i < g.columns.length := arity ▸ fi
    have read := column w count ⟨i, fi⟩ g.columns[i] (List.getElem?_eq_getElem ci)
    simp [cols, Internal.readField, read, Except.map, Except.mapError]
  refine ⟨count, ⟨g.numRows.toNat, cols⟩, ?_, ?_, rows rs count, ?_⟩
  · simp [Internal.scanGroup, Int.not_lt.mpr nonneg, Nat.not_lt.mpr size,
      Nat.not_lt.mpr budget, ← arity, reads, Bind.bind, Except.bind, pure, Except.pure]
  · simp [cols, List.map_ofFn, Function.comp_def]
  · rw [rows rs count, typed]

end Mixed

namespace Fallback

public theorem rowCount (w : V2.Fallback.GroupWire l s start fs g rs) (pos : 0 < fs.length) :
    rs.length = g.numRows.toNat :=
  Mixed.rowCount (Mixed.of_dictionary w) pos

public theorem group (w : V2.Fallback.GroupWire l s start fs g rs) (pos : 0 < fs.length)
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells) :
    rs.length = g.numRows.toNat ∧
      ∃ batch, Internal.scanGroup l s start fs g = .ok batch ∧
        batch.columns.map Prod.fst = fs ∧ batch.rows = rs.map List.ofFn ∧
        batch.rows.mapM (Internal.typedRow (ToIpc.schema fs)) = .ok rs :=
  Mixed.group (Mixed.of_dictionary w) pos arity nonneg size budget

end Fallback

public theorem rowCount (w : GroupWire l s start fs g rs) (pos : 0 < fs.length) :
    rs.length = g.numRows.toNat :=
  Fallback.rowCount (Fallback.of_indexed w) pos

public theorem group (w : GroupWire l s start fs g rs) (pos : 0 < fs.length)
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells) :
    rs.length = g.numRows.toNat ∧
      ∃ batch, Internal.scanGroup l s start fs g = .ok batch ∧
        batch.columns.map Prod.fst = fs ∧ batch.rows = rs.map List.ofFn ∧
        batch.rows.mapM (Internal.typedRow (ToIpc.schema fs)) = .ok rs :=
  Fallback.group (Fallback.of_indexed w) pos arity nonneg size budget

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2
