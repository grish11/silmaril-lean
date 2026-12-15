module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Reader.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.Reader.Defs

/-! Opt-in BUFFER-compressed mixed Decimal128 records. The shared codec
probe and expansion act on the original Message and body. Only the
buffer descriptors change before the positional column reads. -/

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed

open Temporal
open Arrow hiding Limits
open Date64.Mixed.Compressed (Limits Codec readCodec expand)

@[expose] public section

inductive Error where
  | mixed (cause : Mixed.Error)
  | compression (cause : Date64.Mixed.Compressed.Error)
  | precision (position : Nat)
  deriving DecidableEq, Repr

/-- Compression metadata checks descriptor arity. Keep the logical
type and exact decimal parameters for the positional column reads. -/
def descriptor (f : Mixed.Field) : Arrow.Field :=
  ⟨f.name, true, match f.layout.kind with | .primitive k => k | _ => .int32⟩

def readPacked (obs : ObservationLimits) (fs : List Mixed.Field) (batch : RecordBatch)
    (parts : List KBytes) : Except Mixed.Error Mixed.Result := do
  let (buffers, body) := Writer.packBuffers 0 parts
  let plan ← (MixedFlat.bindBatch {observation := obs} (fs.map Mixed.Field.layout)
    (MixedFlat.Timestamp.recordMetadata {batch with buffers} body.len) body).mapError .layout
  let cs ← Time.Mixed.mapGroups Mixed.Field.layout fs plan.assignment (Mixed.readColumn obs.ipc body)
  return ⟨fs, batch.rowCount, cs⟩

/-- Check the complete metadata against the selected codec and charge
the physical and cumulative budgets before expansion. -/
def readWith (limits : Limits) (sch msg body : KBytes) (prior : Nat) (codec : Codec) :
    Except Error Mixed.Result := do
  let obs := limits.observation
  let fs ← (Mixed.readSchema obs.ipc sch).mapError (.mixed ∘ .ipc)
  let m ← (BodyCompression.readMetadataWith codec.tag obs.ipc (fs.map descriptor) msg).mapError
    (.compression ∘ .metadata)
  if m.bodyLength > obs.ipc.bodyBytes then throw (.mixed (.ipc (.limit .bodyBytes)))
  (Body.checkBudget obs fs.length (prior + m.batch.rowCount)).mapError (.mixed ∘ .ipc)
  let parts ← (expand limits codec m.bodyLength body m.batch.buffers).mapError .compression
  (readPacked obs fs m.batch parts).mapError .mixed

/-- A present table defaults to LZ4_FRAME. Absence, malformed tables
and failed reads never fall back to a different record path. -/
def readRecord (limits : Limits) (sch msg body : KBytes) (prior : Nat) : Except Error Mixed.Result := do
  let codec ← (readCodec limits.observation.ipc msg).mapError .compression
  readWith limits sch msg body prior codec

end

private def checkError : Mixed.CheckedError → Error
  | .physical e => .mixed e
  | .precision i => .precision i

/-- Reuse the mathematical digit check after reading every column.
The field index counts all positions, including non-decimal fields. -/
public def readChecked (limits : Limits) (sch msg body : KBytes) (prior : Nat) : Except Error Mixed.Result := do
  let out ← readRecord limits sch msg body prior
  (Mixed.check 0 out.columns).mapError checkError
  return out

end Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed
