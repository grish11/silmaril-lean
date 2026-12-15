module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Defs
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Source.Defs
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Group
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Column
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
open Snapshot.FlatInt32Dictionary.V2 (Rows)
open Snapshot.FlatInt32Dictionary.V2.Codec (WithinBudget)
open DictionaryChunk.V2.Snappy.Scanner (Budget)

variable {l : Limits} {cap : Budget} {s : Bytes} {footerStart : Nat} {fs : List FlatScan.Field}
  {g : Footer.RowGroup} {rs : Rows fs}

public theorem rowCount (w : GroupWire l s footerStart fs g rs) (pos : 0 < fs.length) :
    rs.length = g.numRows.toNat := by
  obtain ⟨_, _, _, wire, slots⟩ := w ⟨0, pos⟩
  simpa using (congrArg List.length slots).trans (frames wire).2.2.2.2.2

private theorem column (w : GroupWire l s footerStart fs g rs) (count : rs.length = g.numRows.toNat)
    (i : Fin fs.length) (c : Footer.ColumnChunk) (at_ : g.columns[i.val]? = some c)
    (budget : WithinBudget cap c.metadata) :
    readColumn l cap s footerStart g.numRows.toNat i.val fs[i.val] c = .ok (Mixed.cells rs count i) := by
  obtain ⟨_, _, found, wire, eq⟩ := w i
  cases Option.some.inj (found.symm.trans at_)
  obtain ⟨⟨arr, h⟩, run, slots⟩ := read i.val wire budget
  have same : arr = (rs.map (· i)).toArray := by
    simpa using congrArg List.toArray (slots.trans eq.symm)
  subst arr
  exact run

public theorem group {sn : Snapshot.Checked} (index : Nat)
    (w : GroupWire l sn.bytes sn.footer.start fs g rs) (pos : 0 < fs.length)
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells)
    (caps : ∀ c ∈ g.columns, WithinBudget cap c.metadata) :
    rs.length = g.numRows.toNat ∧ decodeGroup l cap fs sn index g = .ok rs := by
  have count := rowCount w pos
  let cols := List.ofFn fun i : Fin fs.length => (fs[i.val], Mixed.cells rs count i)
  have reads : (fs.zip g.columns).zipIdx.mapM
      (readField l cap sn.bytes sn.footer.start g.numRows.toNat) = .ok cols := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_of_length_eq_of_get (by simp [cols, arity])
    intro i _ hi
    have fi : i < fs.length := by simpa [cols] using hi
    have ci : i < g.columns.length := arity ▸ fi
    have run := column w count ⟨i, fi⟩ g.columns[i] (List.getElem?_eq_getElem ci) (caps _ (List.getElem_mem ci))
    simp [cols, readField, run, Except.map]
  have rows := Mixed.rows rs count
  change (FlatScan.Batch.mk _ cols).rows = _ at rows
  have typed := Mixed.typed rs
  rw [← rows] at typed
  exact ⟨count, by
    simp [decodeGroup, Int.not_lt.mpr nonneg, Nat.not_lt.mpr size, Nat.not_lt.mpr budget,
      ← arity, reads, Bind.bind, Except.bind, typed, Except.mapError]⟩

public theorem decodeGroup_first_error {sn : Snapshot.Checked} (index : Nat)
    {before after : List ((FlatScan.Field × Footer.ColumnChunk) × Nat)}
    {field : FlatScan.Field} {c : Footer.ColumnChunk} {i : Nat} {e : V2.Codec.WithPlain.Error}
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells)
    (split : (fs.zip g.columns).zipIdx = before ++ ((field, c), i) :: after)
    (earlier : ∀ x ∈ before, ∃ u : Chunk,
      u.Wire l sn.bytes sn.footer.start x.1.1 g.numRows.toNat x.1.2.metadata ∧ WithinBudget cap x.1.2.metadata)
    (failed : readColumn l cap sn.bytes sn.footer.start g.numRows.toNat i field c = .error e) :
    decodeGroup l cap fs sn index g = .error e := by
  have reads : (before ++ ((field, c), i) :: after).mapM
      (readField l cap sn.bytes sn.footer.start g.numRows.toNat) = .error e := by
    clear split
    induction before with
    | nil => simp [readField, failed, Except.map, Bind.bind, Except.bind]
    | cons item rest ih =>
      obtain ⟨_, w, cap_⟩ := earlier item (.head _)
      obtain ⟨v, ok, _⟩ := read item.2 w cap_
      have tail := ih (fun x hx => earlier x (.tail _ hx))
      simp [readField, ok, tail, Except.map, Bind.bind, Except.bind]
  rw [← split] at reads
  simp [decodeGroup, Int.not_lt.mpr nonneg, Nat.not_lt.mpr size, Nat.not_lt.mpr budget,
    ← arity, reads, Bind.bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
