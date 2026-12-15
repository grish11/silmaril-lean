module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Arrow.Defs
public import Silmaril.Formats.Parquet.ListFile.V2Plain.Wire
import Silmaril.Formats.Parquet.ListFile.V2Plain.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Semantics.Relational.Table.Thms

namespace Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow

open Silmaril.Formats Parquet ListFile.V2Plain ListFile.V2Plain.ToArrow
open Arrow.RecursiveSchema.Stream
open Silmaril.Relational

public theorem names {l : Limits} {r : Root} (o : Origin l r) :
    ∃ outer leaf : Footer.SchemaElement,
      o.metadata.schema[1]? = some outer ∧ o.metadata.schema[3]? = some leaf ∧
      outer.repetition = some .optional ∧ leaf.repetition = some .optional ∧
      leaf.physicalType = some .int32 ∧ leaf.name = "element" ∧
      Events.declarations (Events.signature (schema o.names.outer).fields) =
        [(some outer.name, .node (some outer.name) true .list [.node (some leaf.name) true .int32 []])] := by
  obtain ⟨_, w⟩ := o.wire
  rw [w.schema, Events.declarations_signature]
  exact ⟨o.names.shape.outer, o.names.shape.element, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem elements_inj : Function.Injective elements := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [elements]
  | cons x xs ih =>
    cases ys with
    | nil => simp [elements] at eq
    | cons y ys =>
      obtain ⟨h, t⟩ := List.cons.inj eq
      have : x = y := by cases x <;> cases y <;> simp_all
      rw [this, ih t]

public theorem cell_injective : Function.Injective cell := by
  intro x y eq
  cases x <;> cases y <;> simp [cell] at eq ⊢
  exact elements_inj eq

public theorem erase_batch (name : String) (rows : List ListPage.Row) :
    Events.eraseBatch (ToArrow.batch name rows) = observation rows :=
  Events.eraseBatch_ofBatch _ _ _ (by simp [observation])

public theorem erase_table (name : String) (groups : Groups) :
    (groups.flatMap fun rows => Events.rowsOfBatch (schema name).fields (observation rows)
      (rows_fit name rows)).map Events.eraseRow = (observation groups.flatten).rows := by
  have one (rows : List ListPage.Row) :
      (Events.rowsOfBatch (schema name).fields (observation rows) (rows_fit name rows)).map Events.eraseRow =
        (observation rows).rows := by
    simpa [Events.eraseBatch, ToArrow.batch, Events.ofBatch] using
      congrArg Arrow.RecursiveSchema.Batch.Rows.Observation.rows (erase_batch name rows)
  induction groups with
  | nil => rfl
  | cons xs gs ih =>
    rw [List.flatMap_cons, List.map_append, one, ih]
    simp [observation]

public theorem exact_events {E : Type} (name : String) (gs : Groups) (term : Arrow.Events.Termination E) :
    Exact (events name gs term) name gs term := by
  refine ⟨rfl, ?_⟩
  simp [events, Arrow.Events.EventStream.collect, Arrow.Events.Trace.collect, Arrow.Events.Trace.rows,
    Except.map, List.flatMap_map, ToArrow.batch, Events.ofBatch]

public theorem project {r : Root} {l : Limits} {src : Bytes} {name : String} {parts : List Pages}
    {term : Arrow.Events.Termination Failure} (obs : Observes r l src name parts term) :
    Exact (ToArrow.read r l src) name (parts.map groupRows) term := by
  have groups (i : Fin (signature name).width) :
      ((parts.map (table name)).map AlignedColumns.ofRows).map (·.values i) = parts.map groupRows := by
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun ps _ => (ListFile.V2Plain.batch name ps i).2
  unfold ToArrow.read
  rw [obs.1]
  simp only [show (signature name).width = 1 from rfl, ↓reduceDIte, groups]
  exact exact_events name _ _

public theorem cuts {l : Limits} {r : Root} (f : File l r) :
    ((f.parts.map groupRows).map (ToArrow.batch f.names.outer)).map (·.rowCount) =
      f.metadata.rowGroups.map (·.numRows.toNat) := by
  have count (rows : List ListPage.Row) : (ToArrow.batch f.names.outer rows).rowCount = rows.length :=
    congrArg Arrow.RecursiveSchema.Batch.Rows.Observation.rowCount (erase_batch f.names.outer rows)
  simpa [List.map_map, Function.comp_def, count] using (counts f.toOrigin f.ordered).1

public theorem empty_group {l : Limits} {r : Root} (f : File l r)
    (i : Nat) (hi : i < f.metadata.rowGroups.length) (zero : f.metadata.rowGroups[i].numRows = 0) :
    ∃ hp : i < f.parts.length, f.parts[i] ≠ [] ∧
      ((f.parts.map groupRows).map (ToArrow.batch f.names.outer))[i]? = some (ToArrow.batch f.names.outer []) := by
  obtain ⟨hp, w⟩ := group_at f i hi
  obtain ⟨pages, emptyRows, _⟩ := zero_rows f.toOrigin w zero
  exact ⟨hp, pages, by simp [hp, emptyRows]⟩

end Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow
