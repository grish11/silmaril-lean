module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Open.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Defs
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.Open

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events

/-- Ordered INT32 bindings already supply the arity, names and repetitions.
Only the leaf child counts remain to be checked. -/
theorem FlatSchema.of_leaves {snapshot : Snapshot.Checked} {names : List String}
    (ls : FlatColumn.Expanded.OrderedInt32.Leaves snapshot names)
    (childless : ∀ i, (ls.binding i).leaf.numChildren.getD 0 = 0) :
    FlatSchema snapshot.metadata.schema :=
  Proofs.Formats.Parquet.FlatProjection.Events.Open.flat_of_leaves ls childless

/-- On a distinct flat schema the name search recovers the supplied binding. -/
theorem bindColumn_complete {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection}
    (flat : FlatSchema snapshot.metadata.schema) (b : FlatColumn.Binding snapshot selection) :
    FlatColumn.bindColumn snapshot selection = .ok b :=
  Proofs.Formats.Parquet.FlatProjection.Events.Open.bindColumn_complete flat b

/-- Either INT32 repetition binds at its original footer ordinal. -/
theorem bindOrdinal_int32_complete {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    (flat : FlatSchema snapshot.metadata.schema) (b : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩)
    (limits : Footer.Limits) :
    bindOrdinal limits snapshot b.columnOrdinal = .ok (.int32 name layout b) :=
  Proofs.Formats.Parquet.FlatProjection.Events.Open.bindOrdinal_int32_complete flat b limits

/-- A strict snapshot, a flat schema, source limits and the requested INT32
bindings determine the actual open. No chunk or page reads are needed. -/
theorem openFile_int32_complete {limits : Limits} {input : Bytes} {ordinals : Array Nat} {checked : Checked}
    (snapshot : Snapshot.check (Failure := Unit) limits.primitive.column.snapshot input = .ok checked.snapshot)
    (flat : FlatSchema checked.snapshot.metadata.schema) (fits : OpenFits limits checked ordinals)
    (selected : ∀ i, ∃ name layout b, checked.bindings i = .int32 name layout b) :
    openFile limits input ordinals = .ok checked :=
  Proofs.Formats.Parquet.FlatProjection.Events.Open.openFile_int32_complete snapshot flat fits selected

end Silmaril.Formats.Parquet.FlatProjection.Events
