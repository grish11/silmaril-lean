module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

/-- Collecting the rows of a typed trace concatenates the INT32 slots
at the same position across its batches, including every null. -/
theorem collectedColumn_int32 {schema : Schema} {ε : Type*} {trace : Arrow.Events.Trace schema Cell ε}
    {i : Fin schema.width} {nullable : Bool} {parts : List (List (Option Int32))}
    (typed : (schema.kind i).2 = .int32 nullable)
    (batches : (observation trace).batches.map (fun b => b.columns[i.val]?) =
      parts.map (fun slots => some (.int32 slots))) :
    collectedColumn? trace.collect.table i.val = some (.int32 parts.flatten) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect.collectedColumn_int32 typed batches

/-- Project the actual Arrow event collection at EOS. The independent
chunk witnesses supply all slots in footer group order. The outer option
records position lookup, and the INT32 column contains nullable cells. -/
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
        .ok (.eos, some (.int32 (List.ofFn expected).flatten)) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect.readAll_collect_int32
    opened selected witness read eos

end Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
