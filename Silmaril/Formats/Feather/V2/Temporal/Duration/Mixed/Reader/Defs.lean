module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Reader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.Reader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in uncompressed little-endian IPC V5 records. Tag 18 uses
Duration's signed word decoder. Other fields go through Time.Mixed. -/

namespace Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed

open Arrow

@[expose] public section

inductive Kind where
  | duration (unit : TimeUnit)
  | other (kind : Time.Mixed.Kind)
  deriving DecidableEq, Repr

/-- Every admitted field is nullable. Names need not be unique. -/
structure Field where
  name : String
  kind : Kind
  deriving DecidableEq, Repr

/-- The primitive layout assigns two descriptors to Duration.
The value decoder always reads eight bytes per slot. -/
def Field.layout (f : Field) : MixedFlat.Field :=
  match f.kind with
  | .duration _ => ⟨f.name, true, .primitive .int32⟩
  | .other k => (Time.Mixed.Field.mk f.name k).layout

end

private def readKind (s : KBytes) (tag : Nat) (t : Table) : Except Arrow.Error Kind := do
  if tag = 18 then return .duration (← Duration.readType s tag t)
  return .other (← Time.Mixed.readKind s tag t)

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

/-- Use the same nullable field envelope for every union variant. -/
public def readSchema (ipc : Limits) (s : KBytes) : Except Arrow.Error (List Field) := do
  let (tag, t, len) ← messageParts ipc s
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if len ≠ 0 then throw (.malformed .bodyLength)
  readFields ipc s t

@[expose] public section

inductive Column where
  | duration (unit : TimeUnit) (ticks : Counts)
  | other (column : Time.Mixed.Column)
  deriving DecidableEq, Repr

structure Result where
  fields : List Field
  rowCount : Nat
  columns : List Column
  deriving DecidableEq, Repr

inductive Error where
  | ipc (cause : Arrow.Error)
  | layout (cause : MixedFlat.Error)
  | duration (position : Nat) (cause : Arrow.Error)
  | other (cause : Time.Mixed.Error)
  deriving DecidableEq, Repr

def readColumn (ipc : Limits) (body : KBytes) {rows : Nat}
    (i : Nat) (f : Field) (g : MixedFlat.Group rows) : Except Error Column := do
  match f.kind with
  | .duration u =>
    let xs ← (Duration.readBody ipc ⟨rows, [g.node], g.buffers⟩ body).mapError (.duration i)
    return .duration u xs
  | .other k =>
    return .other (← (Time.Mixed.readColumn ipc body i ⟨f.name, k⟩ g).mapError .other)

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
  let cs ← Time.Mixed.mapGroups Field.layout fs plan.assignment (readColumn limits.ipc body)
  return ⟨fs, batch.rowCount, cs⟩

end
end Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed
