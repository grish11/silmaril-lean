module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Trace
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Schema
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import Silmaril.Semantics.Relational.Table.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch
open RecursiveSchema
open Tree.Physical.Rows.Events (projectObservation)
open Tree.Physical.Rows.Events.ToIpc (ipcObservation ipcRow ipcRow_map ipcValue)
open Arrow.RecursiveSchema.Stream.Events (projectCells)

variable {s : Scan.Schema String WholeFile.Kind} {limits : Int32ByteArrayGroup.Limits}
  {sl : Snapshot.Limits} {snapshot : Snapshot.Checked} {compiled : Tree.Physical.Compiled sl snapshot}
  {caps : Tree.Physical.Limits} {group : Nat} {g : Footer.RowGroup} {cols : Scan.Columns s WholeFile.Value}

/-- At width zero the row count cannot be inferred from any column. -/
private theorem rows_ext {α : Type} {xs ys : List (List α)} {n : Nat}
    (len : xs.length = ys.length) (left : ∀ row ∈ xs, row.length = n) (right : ∀ row ∈ ys, row.length = n)
    (columns : ∀ j : Fin n, xs.map (·[j.val]?) = ys.map (·[j.val]?)) : xs = ys := by
  apply List.ext_getElem len
  intro i hx hy
  have lx := left _ (List.getElem_mem hx)
  have ly := right _ (List.getElem_mem hy)
  apply List.ext_getElem (lx.trans ly.symm)
  intro j a b
  have h := congrArg (fun zs : List (Option α) => zs[i]?) (columns ⟨j, by omega⟩)
  simpa [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy,
    List.getElem?_eq_getElem a, List.getElem?_eq_getElem b] using h

private theorem ipc_column (p : Scan.Projection (signature s)) (j : Fin p.width)
    (obs : Tree.Physical.Rows.Observation) {atoms : List (ListPath.Rows.Atom Tree.Physical.Rows.Payload)}
    (original : obs.rows.map (·[(p.index j).val]?) = atoms.map (fun a => some (a.word.map Tree.Physical.Rows.Value.leaf))) :
    (ipcObservation (projectObservation p obs)).rows.map (·[j.val]?) =
      atoms.map (fun a => some (a.word.map fun v => ipcValue (.leaf v))) := by
  have cells := congrArg (List.map (fun cell : Option (Option Tree.Physical.Rows.Value) =>
    some ((cell.getD none).map ipcValue))) original
  simpa [ipcObservation, projectObservation, ipcRow_map, projectCells, List.map_map, Option.map_map,
    Function.comp_def] using cells

public theorem projected_batch (result : Tree.Physical.Rows.Checked compiled caps group)
    (p : Scan.Projection (signature s)) (flat : compiled.schema.fields = fields s)
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, Physical.ColumnBounds limits caps snapshot g i.val) :
    ipcObservation (projectObservation p result.observation) = Binary.batch (request p) cols := by
  obtain ⟨width, matching, single⟩ := flat_layout flat
  obtain ⟨count, columns, trace, positions⟩ :=
    Physical.project_group result (request p) width matching groupAt wire bounds
  rw [flat] at trace
  have actual : Tree.Rows.Projection.traceFor Tree.Physical.Rows.cells (Tree.Physical.Rows.schemaWidths compiled)
      (List.ofFn (primitive s)).length sl.maxSchemaDepth ((List.ofFn (primitive s)).map .leaf)
      result.observation.rows = some columns := by simpa only [List.length_ofFn, fields] using trace
  have rows : (ipcObservation (projectObservation p result.observation)).rows = (Binary.batch (request p) cols).rows := by
    apply rows_ext (n := p.width)
    · simpa [ipcObservation, projectObservation, result.rows_exact.1, Binary.batch] using count
    · simp [ipcObservation, projectObservation, ipcRow_map, projectCells]
    · simp [Binary.batch, Binary.row, request]
    · intro j
      obtain ⟨atoms, found, _, payloads⟩ := positions j
      have h := trace_column single actual (by simp) found
      exact (ipc_column p j result.observation h).trans payloads
  exact congrArg₂ Arrow.RecursiveSchema.Batch.Rows.Observation.mk count rows

public theorem empty_projection (result : Tree.Physical.Rows.Checked compiled caps group)
    {source : Tree.Physical.Rows.Events.Signature} :
    ipcObservation (projectObservation (⟨0, Fin.elim0⟩ : Scan.Projection source) result.observation) =
      ⟨result.observation.rowCount, List.replicate result.observation.rowCount []⟩ := by
  simp [ipcObservation, projectObservation, projectCells, ipcRow, List.map_map, Function.comp_def,
    List.map_const', result.rows_exact.1]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch
