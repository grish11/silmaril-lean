module

public import Silmaril.Formats.Feather.V2.Decimal128.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Reader.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Reader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in uncompressed little-endian IPC V5 records. Tag 7 uses
Decimal128's signed word decoder. Other fields go through Duration.Mixed. -/

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed

open Arrow Temporal

@[expose] public section

inductive Kind where
  | decimal (params : Parameters)
  | other (kind : Duration.Mixed.Kind)
  deriving DecidableEq, Repr

/-- Every admitted field is nullable. Names need not be unique. -/
structure Field where
  name : String
  kind : Kind
  deriving DecidableEq, Repr

/-- INT32 selects only the two-buffer descriptor layout. Decimal128
keeps its own logical tag and reads sixteen bytes per slot. -/
def Field.layout (f : Field) : MixedFlat.Field :=
  match f.kind with
  | .decimal _ => ⟨f.name, true, .primitive .int32⟩
  | .other k => (Duration.Mixed.Field.mk f.name k).layout

end

private def readKind (s : KBytes) (tag : Nat) (t : Table) : Except Arrow.Error Kind := do
  if tag = 7 then return .decimal (← Decimal128.readType s tag t)
  return .other (← Duration.Mixed.readKind s tag t)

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
  | decimal (params : Parameters) (xs : Coefficients)
  | other (column : Duration.Mixed.Column)
  deriving DecidableEq, Repr

structure Result where
  fields : List Field
  rowCount : Nat
  columns : List Column
  deriving DecidableEq, Repr

inductive Error where
  | ipc (cause : Arrow.Error)
  | layout (cause : MixedFlat.Error)
  | decimal (position : Nat) (cause : Arrow.Error)
  | other (cause : Duration.Mixed.Error)
  deriving DecidableEq, Repr

def readColumn (ipc : Limits) (body : KBytes) {rows : Nat}
    (i : Nat) (f : Field) (g : MixedFlat.Group rows) : Except Error Column := do
  match f.kind with
  | .decimal params =>
    let xs ← (Decimal128.readBody ipc ⟨rows, [g.node], g.buffers⟩ body).mapError (.decimal i)
    return .decimal params xs
  | .other k =>
    return .other (← (Duration.Mixed.readColumn ipc body i ⟨f.name, k⟩ g).mapError .other)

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

inductive CheckedError where
  | physical (cause : Error)
  | precision (position : Nat)
  deriving DecidableEq, Repr

end

/-- Schema admission bounds the precision to 1–38. Use unbounded
magnitude, even at the signed minimum. Scale does not enter this test. -/
private def fits : Column → Bool
  | .decimal p xs =>
    let bound := 10 ^ p.precision.toInt.toNat
    xs.all (fun x => x.all fun n => n.natAbs < bound)
  | .other _ => true

private def check : Nat → List Column → Except CheckedError Unit
  | _, [] => .ok ()
  | i, c :: cs => if fits c then check (i + 1) cs else .error (.precision i)

/-- Finish all physical reads before testing present decimal coefficients.
Report the first failing ordinal even when field names repeat. -/
public def readChecked (limits : ObservationLimits) (sch msg body : KBytes) (prior : Nat) :
    Except CheckedError Result := do
  let out ← (readRecord limits sch msg body prior).mapError .physical
  check 0 out.columns
  return out

end Silmaril.Formats.Feather.V2.Decimal128.Mixed
