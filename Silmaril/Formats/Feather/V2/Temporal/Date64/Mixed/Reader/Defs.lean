module

public import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Defs
public import Silmaril.Formats.Arrow.DateValues.Defs

/-! Opt-in reader for one delimited uncompressed IPC V5 record.
The fixed-width layout is used only to partition the descriptor vector.
Each DATE decoder reads the original buffers with its own width and unit. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed

open Arrow

inductive Field where
  | mixed (field : MixedFlat.Timestamp.Field)
  | date (name : String) (unit : DateValues.Unit)

/-- DATE has two buffers irrespective of the width of its values. -/
def Field.layout : Field → MixedFlat.Field
  | .mixed f => f.layout
  | .date name _ => ⟨name, true, .primitive .int32⟩

inductive Column where
  | mixed (column : MixedFlat.Timestamp.Column)
  | date (unit : DateValues.Unit) (values : DateValues.Column)
  deriving DecidableEq, Repr

structure Result where
  schema : SchemaReader.Schema
  rowCount : Nat
  columns : List Column
  deriving DecidableEq

inductive Error where
  | ipc (cause : Arrow.Error)
  | binding (cause : MixedFlat.Timestamp.Error)
  | layout (cause : MixedFlat.Error)
  | column (position : Nat) (cause : Arrow.Error)
  | date (position : Nat) (cause : DateValues.Error)
  deriving DecidableEq, Repr

def bindField (f : SchemaReader.Field) (i : Nat) : Except MixedFlat.Timestamp.Error Field := do
  match f.type with
  | .date unit =>
    if !f.nullable then throw (.fieldType i f.type)
    return .date f.name (match unit with | .day => .day | .millisecond => .millisecond)
  | _ => return .mixed (← MixedFlat.Timestamp.bindField f i)

def readColumn (limits : Limits) (body : KBytes) (i : Nat) (field : Field)
    {rows : Nat} (g : MixedFlat.Group rows) : Except Error Column := do
  match field with
  | .mixed f =>
    return .mixed (← (MixedFlat.Timestamp.readColumn limits body f g).mapError (.column i))
  | .date _ unit =>
    let ds ← (DateValues.decodeBatch limits unit ⟨8, unit.code, 0, true⟩
      ⟨rows, [g.node], g.buffers⟩ body).mapError (.date i)
    return .date unit ds

def readColumns (limits : Limits) (body : KBytes) {rows : Nat} :
    Nat → List Field → List (MixedFlat.Group rows) → Except Error (List Column)
  | _, [], [] => .ok []
  | i, f :: fs, g :: gs => do
    let c ← readColumn limits body i f g
    return c :: (← readColumns limits body (i + 1) fs gs)
  | _, _, _ => .error (.ipc (.malformed .batchLayout))

/-- The caller supplies the delimited schema and record metadata and the
entire body. Charge preceding rows to both cumulative observation limits. -/
def readRecord (limits : ObservationLimits) (sch msg body : KBytes) (prior : Nat) :
    Except Error Result := do
  let schema ← (SchemaReader.readMessage limits.ipc sch).mapError .ipc
  if schema.endianness ≠ .little then throw (.binding .bigEndian)
  let fields ← (schema.fields.zipIdx.mapM fun (f, i) => bindField f i).mapError .binding
  let message ← (Arrow.readMessage limits.ipc msg).mapError .ipc
  let .recordBatch batch := message.header | throw (.ipc (.malformed .batchLayout))
  (Body.checkBudget limits fields.length (prior + batch.rowCount)).mapError .ipc
  let plan ← (MixedFlat.bindBatch {observation := limits} (fields.map Field.layout)
    (MixedFlat.Timestamp.recordMetadata batch message.bodyLength) body).mapError .layout
  let columns ← readColumns limits.ipc body 0 fields plan.assignment.groups
  return ⟨schema, batch.rowCount, columns⟩

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed
