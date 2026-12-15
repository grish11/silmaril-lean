module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Defs
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Source.Defs
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Group
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Snappy
open Snapshot.FlatInt32Dictionary.V2 (Rows)
open DictionaryChunk.V2.Snappy.Scanner (Budget)

variable {l : Limits} {cap : Budget} {s : Bytes} {start : Nat} {fs : List FlatScan.Field}
  {g : Footer.RowGroup} {rs : Rows fs}

public theorem rowCount (w : GroupWire l s start fs g rs) (pos : 0 < fs.length) :
    rs.length = g.numRows.toNat := by
  obtain ⟨_, _, _, _, _, wire, _, slots⟩ := w ⟨0, pos⟩
  simpa using (congrArg List.length slots).trans wire.total

public theorem column (w : GroupWire l s start fs g rs) (i : Fin fs.length) (c : Footer.ColumnChunk)
    (at_ : g.columns[i.val]? = some c)
    (stored : c.metadata.totalCompressedSize ≤ (cap.stored : Int))
    (expanded : c.metadata.totalUncompressedSize ≤ (cap.expanded : Int)) :
    DictionaryChunk.V2.Snappy.Scanner.scanColumn l.dictionary cap s start fs[i.val] g.numRows.toNat
      c.metadata = .ok (rs.map (· i)) := by
  obtain ⟨_, _, _, _, loc, wire, decl, slots⟩ := w i
  cases Option.some.inj (loc.symm.trans at_)
  rw [wire.sizes.2.2] at stored
  rw [decl.2.2] at expanded
  rw [slots]
  exact DictionaryChunk.V2.Snappy.Scanner.scanColumn_wire wire decl (by omega) (by omega)

public theorem group {sn : Snapshot.Checked} (index : Nat)
    (w : GroupWire l sn.bytes sn.footer.start fs g rs) (pos : 0 < fs.length)
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells)
    (caps : ∀ c ∈ g.columns, c.metadata.totalCompressedSize ≤ (cap.stored : Int) ∧
      c.metadata.totalUncompressedSize ≤ (cap.expanded : Int)) :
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
    obtain ⟨stored, expanded⟩ := caps _ (List.getElem_mem ci)
    have read := column w ⟨i, fi⟩ g.columns[i] (List.getElem?_eq_getElem ci) stored expanded
    simp [cols, readField, read, Except.mapError, Bind.bind, Except.bind, Mixed.cells, count]
  have rows := Mixed.rows rs count
  change (FlatScan.Batch.mk _ cols).rows = _ at rows
  have typed := Mixed.typed rs
  rw [← rows] at typed
  exact ⟨count, by
    simp [decodeGroup, Int.not_lt.mpr nonneg, Nat.not_lt.mpr size, Nat.not_lt.mpr budget,
      ← arity, reads, Bind.bind, Except.bind, typed, Except.mapError]⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy
