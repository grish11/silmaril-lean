module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Reader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Time.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in uncompressed IPC V5 records with nullable Time, DATE,
timestamp, INT32 and ordinary UTF8 fields. The logical type selects
the reader. Only descriptor assignment shares a fixed-width layout. -/

namespace Silmaril.Formats.Feather.V2.Temporal.Time.Mixed

open Arrow

@[expose] public section

inductive Kind where
  | time (unit : TimeUnit)
  | other (type : SchemaReader.FieldType)
  deriving DecidableEq, Repr

/-- Every admitted field is nullable. Names need not be unique. -/
structure Field where
  name : String
  kind : Kind
  deriving DecidableEq, Repr

def Field.layout (f : Field) : MixedFlat.Field :=
  ⟨f.name, true, .primitive (match f.kind with
    | .other (.primitive k) => k
    | _ => .int32)⟩

end

private def readKind (s : KBytes) (tag : Nat) (t : Table) : Except Arrow.Error Kind := do
  if tag = 9 then return .time (← Time.readType s tag t)
  return .other (← readSchemaFieldType s tag t)

private def readField (s : KBytes) (pos : Nat) : Except Arrow.Error Field := do
  let (tag, nullable, f) ← fieldWith s pos
    (fun tag t => do return (tag, ← readKind s tag t))
    (fun name nullable (tag, kind) => (tag, nullable, Field.mk name kind))
  if !nullable then throw (.unsupported (.fieldType tag))
  return f

private def readFields (ipc : Limits) (s : KBytes) (t : Table) : Except Arrow.Error (List Field) := do
  let (_, fs) ← schemaWith ipc s t
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (readField s)
  return fs

/-- Normalize Time's unit and width at tag 9. Companion fields use
the existing IPC type parser. There is no retry on a type error. -/
public def readSchema (ipc : Limits) (s : KBytes) : Except Arrow.Error (List Field) := do
  let (tag, t, len) ← messageParts ipc s
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if len ≠ 0 then throw (.malformed .bodyLength)
  readFields ipc s t

@[expose] public section

inductive Column where
  | time (unit : TimeUnit) (ticks : Counts)
  | other (column : Date64.Mixed.Column)
  deriving DecidableEq, Repr

structure Result where
  fields : List Field
  rowCount : Nat
  columns : List Column
  deriving DecidableEq, Repr

inductive Error where
  | ipc (cause : Arrow.Error)
  | layout (cause : MixedFlat.Error)
  | time (position : Nat) (cause : Time.Error)
  | other (cause : Date64.Mixed.Error)
  deriving DecidableEq, Repr

def readColumn (ipc : Limits) (body : KBytes) {rows : Nat}
    (i : Nat) (f : Field) (g : MixedFlat.Group rows) : Except Error Column := do
  match f.kind with
  | .time u =>
    let xs ← (Time.readBody ipc u ⟨rows, [g.node], g.buffers⟩ body).mapError (.time i)
    return .time u xs
  | .other ty =>
    let bound ← (Date64.Mixed.bindField ⟨f.name, true, ty⟩ i).mapError fun e => .other (.binding e)
    return .other (← (Date64.Mixed.readColumn ipc body i bound g).mapError .other)

/-- Map a column reader over any checked assignment. The assignment's
fieldsExact fixes the zip length. Ordinals also identify decoder errors. -/
def mapGroups {F C E : Type} {rows : Nat} {nodes : List FieldNode} {counts : List Nat}
    {buffers : List Buffer} (layout : F → MixedFlat.Field) (fs : List F)
    (a : MixedFlat.Assignment rows (fs.map layout) nodes counts buffers)
    (read : Nat → F → MixedFlat.Group rows → Except E C) : Except E (List C) :=
  (fs.zip a.groups).zipIdx.mapM fun ((f, g), i) => read i f g

/-- Check global descriptor order, exact body extent and cumulative
budgets before mapping each field onto its original buffer group. -/
def readRecord (limits : ObservationLimits) (sch msg body : KBytes) (prior : Nat) :
    Except Error Result := do
  let fs ← (readSchema limits.ipc sch).mapError .ipc
  let m ← (Arrow.readMessage limits.ipc msg).mapError .ipc
  let .recordBatch batch := m.header | throw (.ipc (.malformed .batchLayout))
  (Body.checkBudget limits fs.length (prior + batch.rowCount)).mapError .ipc
  let plan ← (MixedFlat.bindBatch {observation := limits} (fs.map Field.layout)
    (MixedFlat.Timestamp.recordMetadata batch m.bodyLength) body).mapError .layout
  let cs ← mapGroups Field.layout fs plan.assignment (readColumn limits.ipc body)
  return ⟨fs, batch.rowCount, cs⟩

end
end Silmaril.Formats.Feather.V2.Temporal.Time.Mixed
