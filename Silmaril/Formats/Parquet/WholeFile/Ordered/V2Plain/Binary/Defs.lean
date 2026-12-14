module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary

open Silmaril.Relational

/-- Interpret physical BYTE_ARRAY as ordinary Arrow Binary (i32 offsets). -/
def field : String × Kind → Arrow.RecursiveSchema.Field Arrow.RecursiveSchema.Binary.Kind
  | (name, .int32 layout) => .node name (layout == .optional) (.wire .int32) []
  | (name, .byteArray layout) => .node name (layout == .optional) .binary []

/-- Only present cells contribute a payload. Binary carries the original octets. -/
def value : (kind : Kind) → Value kind → Arrow.RecursiveSchema.Binary.Rows.Value
  | .int32 _, x => .int32 x
  | .byteArray _, x => .binary x.toList

variable {s : Scan.Schema String Kind}

/-- Only requested required fields must be free of nulls. The other
positions and the physical encoding of every field are immaterial. -/
def RequiredSlots (q : Scan.Projection s) (g : Scan.Columns s Value) : Prop :=
  ∀ j : Fin q.width, (s.kind (q.index j)).2.layout = .required →
    ∀ v ∈ g.values (q.index j), v.isSome

def schema (q : Scan.Projection s) : Arrow.RecursiveSchema.Binary.Schema :=
  ⟨List.ofFn fun j => field (s.kind (q.index j))⟩

def row (q : Scan.Projection s) (r : Scan.Row s Value) : Arrow.RecursiveSchema.Binary.Rows.Row :=
  List.ofFn fun j => (r (q.index j)).map (value (s.kind (q.index j)).2)

/-- Preserve the explicit group row count, including for a zero-width projection. -/
def batch (q : Scan.Projection s) (g : Scan.Columns s Value) : Arrow.RecursiveSchema.Binary.Rows.Observation :=
  ⟨g.rowCount, g.toRows.map (row q)⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary
