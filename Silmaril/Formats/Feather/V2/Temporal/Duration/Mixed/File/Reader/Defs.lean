module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Reader.Defs
public import Silmaril.Formats.Arrow.FileReader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in IPC V5 file traversal for nullable mixed Duration records. Both
schemas use the same positional parser before comparison. -/

namespace Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File

open Arrow (FileBlock Limits ObservationLimits)

public structure Index where
  fields : List Mixed.Field
  blocks : List FileBlock
  deriving DecidableEq, Repr

/-- Reuse the native footer and its bounded, ordered Block vector. -/
public def readFooter (ipc : Limits) (s : KBytes) : Except Arrow.Error Index := do
  let (fs, blocks) ← Arrow.fileFooterWith ipc s (Mixed.readFields ipc s)
  return ⟨fs, blocks⟩

@[expose] public section

structure Table where
  fields : List Mixed.Field
  batches : List Mixed.Result
  deriving DecidableEq, Repr

inductive Error where
  | ipc (cause : Arrow.Error)
  | schemaMismatch
  | unsupportedZone
  | record (ordinal : Nat) (cause : Mixed.Error)
  deriving DecidableEq, Repr

/-- Apply the companion timestamp policy even in a file with zero batches. -/
def supportedZone (f : Mixed.Field) : Bool :=
  match f.kind with
  | .other (.other (.timestamp _ zone)) => Arrow.TimestampStream.Ordered.supportedTimezone zone
  | _ => true

/-- Check every indexed extent and the final marker before lookup.
Compare the ordered logical fields, including normalized Duration and Time units. -/
def readIndex (ipc : Limits) (input : KBytes) : Except Error Index := do
  let span ← (Arrow.FileReader.readFooterSpan ipc input).mapError .ipc
  let ix ← (readFooter ipc (input.slice span.start span.length)).mapError .ipc
  let env ← (Arrow.readEnvelope ipc input 8).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .schemaOrder))
  if ¬ Arrow.FileReader.BlocksFit span.start (16 + size) ix.blocks then throw (.ipc (.malformed .batchLayout))
  let marker ← (Arrow.readEnvelope ipc input (span.start - 8)).mapError .ipc
  let .eos := marker | throw (.ipc (.malformed .trailingBytes))
  let fields ← (Mixed.readSchema ipc (input.slice 16 size)).mapError .ipc
  if fields ≠ ix.fields then throw .schemaMismatch
  if !ix.fields.all supportedZone then throw .unsupportedZone
  return ix

/-- Use the fields checked at the index and the original metadata and body
at this ordinal. The record plan checks the Message against the body extent. -/
def readBlock (limits : ObservationLimits) (input : KBytes) (ix : Index) (prior : Nat) (b : FileBlock) :
    Except Mixed.Error Mixed.Result := do
  let env ← (Arrow.readEnvelope limits.ipc input b.offset).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .metadataLength))
  if 8 + size ≠ b.metadataLength then throw (.ipc (.malformed .metadataLength))
  let body ← (Arrow.readBody limits.ipc input (b.offset + b.metadataLength) b.bodyLength).mapError .ipc
  let m ← (Arrow.readMessage limits.ipc (input.slice (b.offset + 8) size)).mapError .ipc
  let .recordBatch batch := m.header | throw (.ipc (.malformed .batchLayout))
  (Arrow.Body.checkBudget limits ix.fields.length (prior + batch.rowCount)).mapError .ipc
  let plan ← (Arrow.MixedFlat.bindBatch {observation := limits} (ix.fields.map Mixed.Field.layout)
    (Arrow.MixedFlat.Timestamp.recordMetadata batch m.bodyLength) body).mapError .layout
  let cs ← Time.Mixed.mapGroups Mixed.Field.layout ix.fields plan.assignment (Mixed.readColumn limits.ipc body)
  return ⟨ix.fields, batch.rowCount, cs⟩

def readBlocks (limits : ObservationLimits) (input : KBytes) (ix : Index) :
    Nat → Nat → List FileBlock → Except Error (List Mixed.Result)
  | _, _, [] => .ok []
  | i, prior, b :: bs => do
    let batch ← (readBlock limits input ix prior b).mapError (.record i)
    let rest ← readBlocks limits input ix (i + 1) (prior + batch.rowCount) bs
    return batch :: rest

/-- An absent ordinal returns none. A selected batch starts at zero
prior rows, regardless of its ordinal. -/
def readAt (limits : ObservationLimits) (input : KBytes) (i : Nat) : Except Error (Option Mixed.Result) := do
  let ix ← readIndex limits.ipc input
  ix.blocks[i]?.mapM fun b => (readBlock limits input ix 0 b).mapError (.record i)

/-- Preserve each indexed record, even a record of length zero. -/
def read (limits : ObservationLimits) (input : KBytes) : Except Error Table := do
  let ix ← readIndex limits.ipc input
  let batches ← readBlocks limits input ix 0 0 ix.blocks
  return ⟨ix.fields, batches⟩

end
end Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File
