module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Reader.Defs
public import Silmaril.Formats.Arrow.FileReader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in IPC V5 file traversal for one nullable, uncompressed Duration
column. Both schemas use the same Duration parser before comparison. -/

namespace Silmaril.Formats.Feather.V2.Temporal.Duration.File

open Arrow (FileBlock Limits ObservationLimits)

public structure Index where
  field : Duration.Field
  blocks : List FileBlock
  deriving DecidableEq, Repr

/-- Reuse the native footer and its bounded, ordered Block vector. -/
public def readFooter (ipc : Limits) (s : KBytes) : Except Arrow.Error Index := do
  let (f, blocks) ← Arrow.fileFooterWith ipc s (Duration.readField ipc s)
  return ⟨f, blocks⟩

@[expose] public section

structure Table where
  field : Duration.Field
  batches : List Counts
  deriving DecidableEq, Repr

inductive Error where
  | ipc (cause : Arrow.Error)
  | schemaMismatch
  | record (ordinal : Nat) (cause : Arrow.Error)
  deriving DecidableEq, Repr

/-- Check every indexed extent and the final marker before lookup.
Compare the original name and normalized unit without rescaling. -/
def readIndex (ipc : Limits) (input : KBytes) : Except Error Index := do
  let span ← (Arrow.FileReader.readFooterSpan ipc input).mapError .ipc
  let ix ← (readFooter ipc (input.slice span.start span.length)).mapError .ipc
  let env ← (Arrow.readEnvelope ipc input 8).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .schemaOrder))
  if ¬ Arrow.FileReader.BlocksFit span.start (16 + size) ix.blocks then throw (.ipc (.malformed .batchLayout))
  let marker ← (Arrow.readEnvelope ipc input (span.start - 8)).mapError .ipc
  let .eos := marker | throw (.ipc (.malformed .trailingBytes))
  let field ← (Duration.readSchema ipc (input.slice 16 size)).mapError .ipc
  if field ≠ ix.field then throw .schemaMismatch
  return ix

/-- At a visited block both the prefix and the Message body length
must match the footer. Reuse the field without reparsing the schema. -/
def readBlock (limits : ObservationLimits) (input : KBytes) (ix : Index) (prior : Nat) (b : FileBlock) :
    Except Arrow.Error Duration.Result := do
  let env ← Arrow.readEnvelope limits.ipc input b.offset
  let .metadata size := env | throw (.malformed .metadataLength)
  if 8 + size ≠ b.metadataLength then throw (.malformed .metadataLength)
  let body ← Arrow.readBody limits.ipc input (b.offset + b.metadataLength) b.bodyLength
  let m ← Arrow.readMessage limits.ipc (input.slice (b.offset + 8) size)
  let .recordBatch batch := m.header | throw (.malformed .batchLayout)
  if m.bodyLength ≠ body.len then throw (.malformed .bodyLength)
  Arrow.Body.checkBudget limits 1 (prior + batch.rowCount)
  return ⟨ix.field, ← Duration.readBody limits.ipc batch body⟩

def readBlocks (limits : ObservationLimits) (input : KBytes) (ix : Index) :
    Nat → Nat → List FileBlock → Except Error (List Counts)
  | _, _, [] => .ok []
  | i, prior, b :: bs => do
    let r ← (readBlock limits input ix prior b).mapError (.record i)
    let tail ← readBlocks limits input ix (i + 1) (prior + r.ticks.length) bs
    return r.ticks :: tail

/-- An absent ordinal has no payload. A selected batch uses fresh
row and cell budgets, irrespective of the preceding index entries. -/
def readAt (limits : ObservationLimits) (input : KBytes) (i : Nat) : Except Error (Option Duration.Result) := do
  let ix ← readIndex limits.ipc input
  ix.blocks[i]?.mapM fun b => (readBlock limits input ix 0 b).mapError (.record i)

/-- Keep the field in an empty file and one list per original batch. -/
def read (limits : ObservationLimits) (input : KBytes) : Except Error Table := do
  let ix ← readIndex limits.ipc input
  return ⟨ix.field, ← readBlocks limits input ix 0 0 ix.blocks⟩

end
end Silmaril.Formats.Feather.V2.Temporal.Duration.File
