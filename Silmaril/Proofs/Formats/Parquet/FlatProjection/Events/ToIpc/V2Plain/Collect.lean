module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Thms
import Silmaril.Semantics.Relational.Table.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect

open Silmaril.Relational
open Silmaril.Formats
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatProjection.Events
open Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

private theorem rows_column {schema : Schema} {ε : Type*} (trace : Arrow.Events.Trace schema Cell ε)
    (i : Fin schema.width) :
    trace.rows.map (· i) = (trace.batches.map (fun b => b.values i)).flatten := by
  unfold Arrow.Events.Trace.rows List.flatMap
  rw [List.map_flatten, List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro b _
  exact congrArg (fun cols : Scan.Columns schema Cell => cols.values i) (AlignedColumns.ofRows_toRows b)

private theorem flatten_int32 {kind : Kind} {nullable : Bool}
    {parts : List (List (Option (Cell kind)))} {slots : List (List (Option Int32))}
    (typed : kind = .int32 nullable)
    (tagged : parts.map (fun xs => some (column kind xs)) = slots.map (fun xs => some (.int32 xs))) :
    column kind parts.flatten = .int32 slots.flatten := by
  subst kind
  have inj : Function.Injective (fun xs => some (Arrow.MixedFlat.Timestamp.Column.int32 xs)) :=
    fun _ _ h => Arrow.MixedFlat.Timestamp.Column.int32.inj (Option.some.inj h)
  have same : parts = slots := (List.map_inj_right inj).mp tagged
  rw [same]
  rfl

theorem collectedColumn_int32 {schema : Schema} {ε : Type*} {trace : Arrow.Events.Trace schema Cell ε}
    {i : Fin schema.width} {nullable : Bool} {parts : List (List (Option Int32))}
    (typed : (schema.kind i).2 = .int32 nullable)
    (batches : (observation trace).batches.map (fun b => b.columns[i.val]?) =
      parts.map (fun slots => some (.int32 slots))) :
    collectedColumn? trace.collect.table i.val = some (.int32 parts.flatten) := by
  have each (b : Scan.Columns schema Cell) :
      (batchInput b).columns[i.val]? = some (column (schema.kind i).2 (b.values i)) := by
    rw [List.getElem?_eq_getElem (by rw [(batchInput_exact b).2.1]; exact i.isLt), (batchInput_exact b).2.2 i]
  change collectedColumn? ⟨schema, trace.rows⟩ i.val = _
  simp only [collectedColumn?, dite_eq_left i.isLt]
  rw [rows_column]
  apply congrArg some
  apply flatten_int32 typed
  simpa only [observation, List.map_map, Function.comp_def, each] using batches

theorem readAll_collect_int32 {checked : Checked} {limits : Limits} {input : Silmaril.Formats.Bytes}
    {ordinals : Array Nat} {trace : Trace checked} {position : Fin checked.width}
    {name : String} {layout : FlatColumn.Layout} {binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩}
    {expected : Fin checked.snapshot.metadata.rowGroups.length → List (Option Int32)}
    (opened : openFile limits input ordinals = .ok checked)
    (selected : checked.bindings position = .int32 name layout binding)
    (witness : ∀ j : Fin checked.snapshot.metadata.rowGroups.length,
      let group := checked.snapshot.metadata.rowGroups[j.val]
      ∃ chunk span, group.columns[binding.columnOrdinal]? = some chunk ∧
        FlatColumn.Expanded.OrderedInt32.Column limits.primitive.column.column.framing group chunk span
          .uncompressed (expected j) layout binding)
    (read : readAll limits input ordinals = .ok ⟨checked.schema, trace⟩) (eos : trace.termination = .eos) :
    ordinals[position.val]? = some binding.columnOrdinal ∧
      (readAll limits input ordinals).collect.map (fun obs => (obs.termination, collectedColumn? obs.table position.val)) =
        .ok (.eos, some (.int32 (List.ofFn expected).flatten)) := by
  obtain ⟨ordinal, _, _, batches⟩ := readAll_int32 opened selected witness read eos
  refine ⟨ordinal, ?_⟩
  have typed : (checked.schema.kind position).2 = .int32 (layout.repetition == .optional) := by
    simp [selected, Bound.field]
  have parts := congrArg (List.map Prod.snd) batches
  have projection := collectedColumn_int32 (trace := trace) (parts := List.ofFn expected) typed
    (by simpa only [List.map_map, List.map_ofFn, Function.comp_def] using parts)
  rw [read]
  change Except.ok (trace.termination, collectedColumn? trace.collect.table position.val) = _
  rw [eos, projection]

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect
