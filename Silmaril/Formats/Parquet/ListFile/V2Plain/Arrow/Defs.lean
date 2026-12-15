module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Defs

/-! One canonical Parquet LIST projected into positional recursive Arrow
events. The only IPC writer here is the shared recursive stream writer. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ListFile.V2Plain.ToArrow

open Arrow.RecursiveSchema (Field Schema)
open Arrow.RecursiveSchema.Batch.Rows (Value RowFits CellFits Observation)
open Arrow.RecursiveSchema.Stream
open Silmaril.Relational

/-- The canonical leaf is named `element`. Neither the root nor the
repeated `list` wrapper contributes an Arrow field. -/
def child : Field := .node (some "element") true .int32 []
def parent (name : String) : Field := .node (some name) true .list [child]
def schema (name : String) : Schema := ⟨[parent name]⟩

def elements (xs : List (Option Int32)) := xs.map (Option.map Value.int32)
def cell (row : ListPage.Row) := row.map fun xs => Value.list (elements xs)
def observation (rows : List ListPage.Row) : Observation :=
  ⟨rows.length, rows.map fun row => [cell row]⟩

private theorem child_fits (x : Option Int32) : CellFits child (x.map Value.int32) := by
  cases x with
  | none => exact .null
  | some _ => exact .int32

private theorem children_fit (xs : List (Option Int32)) :
    RowFits (List.replicate (elements xs).length child) (elements xs) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (child_fits x) ih

theorem cell_fits (name : String) (row : ListPage.Row) : CellFits (parent name) (cell row) := by
  cases row with
  | none => exact .null
  | some xs => exact .list (children_fit xs)

theorem rows_fit (name : String) (rows : List ListPage.Row) :
    ∀ row ∈ (observation rows).rows, RowFits (schema name).fields row := by
  intro row mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  exact .cons (cell_fits name x) .nil

def batch (name : String) (rows : List ListPage.Row) :=
  Events.ofBatch (schema name).fields (observation rows) (rows_fit name rows)

abbrev Groups := List (List ListPage.Row)

def events {E : Type} (name : String) (groups : Groups) (term : Arrow.Events.Termination E) :
    Events.ToIpc.Input E :=
  .ok ⟨Events.signature (schema name).fields, ⟨groups.map (batch name), term⟩⟩

/-- Use the actual returned batches, including those before a read error. -/
def read (r : Root) (l : Limits) (src : Bytes) : Events.ToIpc.Input Failure :=
  match readAll r l src with
  | .error cause => .error cause
  | .ok ⟨s, trace⟩ =>
    if one : s.width = 1 then
      let i := Fin.cast one.symm (0 : Fin 1)
      events (s.kind i).1 (trace.batches.map (·.values i)) trace.termination
    else .error .shape

def convert (r : Root) (l : Limits) (ipc : Arrow.RecursiveSchema.Batch.Limits) (src : Bytes) :=
  Events.ToIpc.emit ipc (read r l src)

/-- A collected table forgets the cuts. Keep the complete typed event
equality alongside the flattened typed observation. -/
def Exact {E : Type} (stream : Events.ToIpc.Input E) (name : String) (groups : Groups)
    (term : Arrow.Events.Termination E) : Prop :=
  stream = events name groups term ∧
    stream.collect = .ok ⟨⟨Events.signature (schema name).fields,
      groups.flatMap fun rows => Events.rowsOfBatch (schema name).fields (observation rows)
        (rows_fit name rows)⟩, term⟩

end Silmaril.Formats.Parquet.ListFile.V2Plain.ToArrow
