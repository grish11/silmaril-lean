module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.File.Reader.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in IPC V5 file traversal for nullable mixed Decimal128 records. Both
schemas use the same positional parser before comparison. -/

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed.File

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

abbrev Mode := Decimal128.File.Mode

structure Table where
  fields : List Mixed.Field
  batches : List Mixed.Result
  deriving DecidableEq, Repr

inductive Error where
  | ipc (cause : Arrow.Error)
  | schemaMismatch
  | unsupportedZone
  | record (ordinal : Nat) (cause : Mixed.CheckedError)
  deriving DecidableEq, Repr

/-- Apply the companion timestamp policy even in a file with zero batches. -/
def supportedZone (f : Mixed.Field) : Bool :=
  match f.kind with
  | .other (.other (.other (.timestamp _ zone))) => Arrow.TimestampStream.Ordered.supportedTimezone zone
  | _ => true

/-- Check every indexed extent and the final marker before lookup.
Compare the ordered logical fields, including exact Decimal128 precision and signed scale. -/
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
  let cs ← Temporal.Time.Mixed.mapGroups Mixed.Field.layout ix.fields plan.assignment (Mixed.readColumn limits.ipc body)
  return ⟨ix.fields, batch.rowCount, cs⟩

end

/-- Only visit after schema admission bounds the precision of each decimal.
Finish the physical record before checking its fields in order. -/
private def visit (mode : Mode) (limits : ObservationLimits) (input : KBytes) (ix : Index)
    (prior : Nat) (b : FileBlock) : Except Mixed.CheckedError Mixed.Result := do
  let out ← (readBlock limits input ix prior b).mapError .physical
  match mode with
  | .physical => return out
  | .checked =>
    Mixed.check 0 out.columns
    return out

private def readBlocks (mode : Mode) (limits : ObservationLimits) (input : KBytes) (ix : Index) :
    Nat → Nat → List FileBlock → Except Error (List Mixed.Result)
  | _, _, [] => .ok []
  | i, prior, b :: bs => do
    let batch ← (visit mode limits input ix prior b).mapError (.record i)
    let rest ← readBlocks mode limits input ix (i + 1) (prior + batch.rowCount) bs
    return batch :: rest

/-- An absent ordinal returns none. A selected batch starts at zero
prior rows, regardless of its ordinal. -/
public def readAt (mode : Mode) (limits : ObservationLimits) (input : KBytes) (i : Nat) :
    Except Error (Option Mixed.Result) := do
  let ix ← readIndex limits.ipc input
  ix.blocks[i]?.mapM fun b => (visit mode limits input ix 0 b).mapError (.record i)

/-- Preserve each indexed record, even a record of length zero. -/
public def read (mode : Mode) (limits : ObservationLimits) (input : KBytes) : Except Error Table := do
  let ix ← readIndex limits.ipc input
  let batches ← readBlocks mode limits input ix 0 0 ix.blocks
  return ⟨ix.fields, batches⟩

end Silmaril.Formats.Feather.V2.Decimal128.Mixed.File
