module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Source.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection

open Silmaril.Relational

/-- Reuse the logical positions on the original physical descriptor. -/
def request {fs : List FlatScan.Field} (q : Scan.Projection (ToIpc.schema fs)) :
    Scan.Projection (physical fs) :=
  ⟨q.width, q.index⟩

/-- Independent V5 frame construction on the original columns. -/
def wire {fs : List FlatScan.Field} (q : Scan.Projection (ToIpc.schema fs)) (parts : List (Rows fs)) : KBytes :=
  WholeFile.Ordered.V2Plain.Binary.Writer.wire (request q) (parts.map (columns fs))

/-- The identical positions on the full Arrow declaration, for comparison
with the native Arrow Events projection. -/
def view {fs : List FlatScan.Field} (q : Scan.Projection (ToIpc.schema fs)) :
    Scan.Projection (Arrow.RecursiveSchema.Stream.Events.signature (Ipc.schema fs).fields) :=
  ⟨q.width, fun i => ⟨(q.index i).val, by
    simp [Arrow.RecursiveSchema.Stream.Events.signature, Ipc.schema, ToIpc.schema]⟩⟩

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection
