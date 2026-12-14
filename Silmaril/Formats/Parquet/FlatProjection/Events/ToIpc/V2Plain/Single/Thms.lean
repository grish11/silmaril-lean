module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Single.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect.Thms
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Single

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events

open Silmaril.Relational

/-- At width one, a named INT32 column determines the entire ordered
row table. Equivalence to the one-batch EOS trace is independent of
the original trace's batch boundaries. -/
theorem singleInt32_equivalent_iff {schema : Scan.Schema String Kind} {trace : Arrow.Events.Trace schema Cell Error}
    {i : Fin schema.width} {name : String} {nullable : Bool} {slots : List (Option Int32)}
    (width : schema.width = 1) (field : schema.kind i = (name, .int32 nullable)) :
    Arrow.Events.EventStream.Equivalent (.ok ⟨schema, trace⟩)
      (.ok ⟨singleInt32Schema name nullable, singleInt32Trace name nullable slots⟩) ↔
    trace.termination = .eos ∧ ToIpc.collectedColumn? trace.collect.table i.val = some (.int32 slots) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Single.singleInt32_equivalent_iff width field

/-- A completed singleton request agrees with a trace built entirely from
the checked leaf descriptor and its independent V2 PLAIN INT32 chunks.
The selected footer ordinal may be nonzero. -/
theorem readAll_single_int32_equivalent {checked : Checked} {limits : Limits} {input : Silmaril.Formats.Bytes}
    {ordinal : Nat} {trace : Trace checked} {position : Fin checked.width}
    {name : String} {layout : FlatColumn.Layout} {binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩}
    {expected : Fin checked.snapshot.metadata.rowGroups.length → List (Option Int32)}
    (opened : openFile limits input #[ordinal] = .ok checked)
    (selected : checked.bindings position = .int32 name layout binding)
    (witness : ∀ j : Fin checked.snapshot.metadata.rowGroups.length,
      let group := checked.snapshot.metadata.rowGroups[j.val]
      ∃ chunk span, group.columns[binding.columnOrdinal]? = some chunk ∧
        FlatColumn.Expanded.OrderedInt32.Column limits.primitive.column.column.framing group chunk span
          .uncompressed (expected j) layout binding)
    (read : readAll limits input #[ordinal] = .ok ⟨checked.schema, trace⟩) (eos : trace.termination = .eos) :
    let nullable := layout.repetition == .optional
    Arrow.Events.EventStream.Equivalent (readAll limits input #[ordinal])
      (.ok ⟨singleInt32Schema name nullable, singleInt32Trace name nullable (List.ofFn expected).flatten⟩) :=
  Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Single.readAll_single_int32_equivalent
    opened selected witness read eos

end Silmaril.Formats.Parquet.FlatProjection.Events
