module

public import Silmaril.Formats.Feather.V2.Decimal128.Reader.Defs
public import Silmaril.Formats.Arrow.FileReader.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in IPC V5 file traversal for one nullable, uncompressed Decimal128
column. Both schemas use the same Decimal128 parser before comparison. -/

namespace Silmaril.Formats.Feather.V2.Decimal128.File

open Arrow (FileBlock Limits ObservationLimits)

public structure Index where
  field : Decimal128.Field
  blocks : List FileBlock
  deriving DecidableEq, Repr

/-- Reuse the native footer and its bounded, ordered Block vector. -/
public def readFooter (ipc : Limits) (s : KBytes) : Except Arrow.Error Index := do
  let (f, blocks) ← Arrow.fileFooterWith ipc s (Decimal128.readField ipc s)
  return ⟨f, blocks⟩

@[expose] public section

structure Table where
  field : Decimal128.Field
  batches : List Coefficients
  deriving DecidableEq, Repr

inductive Mode where
  | physical | checked
  deriving DecidableEq, Repr

inductive Error where
  | ipc (cause : Arrow.Error)
  | schemaMismatch
  | record (ordinal : Nat) (cause : CheckedError)
  deriving DecidableEq, Repr

/-- Check every indexed extent and the final marker before lookup.
Compare the original name, precision and signed scale after width admission. -/
def readIndex (ipc : Limits) (input : KBytes) : Except Error Index := do
  let span ← (Arrow.FileReader.readFooterSpan ipc input).mapError .ipc
  let ix ← (readFooter ipc (input.slice span.start span.length)).mapError .ipc
  let env ← (Arrow.readEnvelope ipc input 8).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .schemaOrder))
  if ¬ Arrow.FileReader.BlocksFit span.start (16 + size) ix.blocks then throw (.ipc (.malformed .batchLayout))
  let marker ← (Arrow.readEnvelope ipc input (span.start - 8)).mapError .ipc
  let .eos := marker | throw (.ipc (.malformed .trailingBytes))
  let field ← (Decimal128.readSchema ipc (input.slice 16 size)).mapError .ipc
  if field ≠ ix.field then throw .schemaMismatch
  return ix

/-- At a visited block both the prefix and the Message body length
must match the footer. Reuse the field without reparsing the schema. -/
def readBlock (limits : ObservationLimits) (input : KBytes) (ix : Index) (prior : Nat) (b : FileBlock) :
    Except Arrow.Error Decimal128.Result := do
  let env ← Arrow.readEnvelope limits.ipc input b.offset
  let .metadata size := env | throw (.malformed .metadataLength)
  if 8 + size ≠ b.metadataLength then throw (.malformed .metadataLength)
  let body ← Arrow.readBody limits.ipc input (b.offset + b.metadataLength) b.bodyLength
  let m ← Arrow.readMessage limits.ipc (input.slice (b.offset + 8) size)
  let .recordBatch batch := m.header | throw (.malformed .batchLayout)
  if m.bodyLength ≠ body.len then throw (.malformed .bodyLength)
  Arrow.Body.checkBudget limits 1 (prior + batch.rowCount)
  return ⟨ix.field, ← Decimal128.readBody limits.ipc batch body⟩

/-- Use the index binding on both paths. Precision is checked only
after physical decoding. Bound the exponent even for a hand-built index. -/
def visit (mode : Mode) (limits : ObservationLimits) (input : KBytes) (ix : Index) (prior : Nat)
    (b : FileBlock) : Except CheckedError Decimal128.Result := do
  let r ← (readBlock limits input ix prior b).mapError .physical
  match mode with
  | .physical => return r
  | .checked =>
    if ¬ (1 ≤ ix.field.params.precision.toInt ∧ ix.field.params.precision.toInt ≤ 38) then
      throw (.physical (.malformed .flatbuffer))
    let bound := 10 ^ r.field.params.precision.toInt.toNat
    if r.coefficients.all (fun x => x.all fun n => n.natAbs < bound) then return r
    else throw .precision

def readBlocks (mode : Mode) (limits : ObservationLimits) (input : KBytes) (ix : Index) :
    Nat → Nat → List FileBlock → Except Error (List Coefficients)
  | _, _, [] => .ok []
  | i, prior, b :: bs => do
    let r ← (visit mode limits input ix prior b).mapError (.record i)
    let tail ← readBlocks mode limits input ix (i + 1) (prior + r.coefficients.length) bs
    return r.coefficients :: tail

/-- An absent ordinal has no payload. A selected batch uses fresh
row and cell budgets, irrespective of the preceding index entries. -/
def readAt (mode : Mode) (limits : ObservationLimits) (input : KBytes) (i : Nat) :
    Except Error (Option Decimal128.Result) := do
  let ix ← readIndex limits.ipc input
  ix.blocks[i]?.mapM fun b => (visit mode limits input ix 0 b).mapError (.record i)

/-- Keep the field in an empty file and one list per original batch. -/
def read (mode : Mode) (limits : ObservationLimits) (input : KBytes) : Except Error Table := do
  let ix ← readIndex limits.ipc input
  return ⟨ix.field, ← readBlocks mode limits input ix 0 0 ix.blocks⟩

end
end Silmaril.Formats.Feather.V2.Decimal128.File
