module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.File.Reader.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.Reader.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.Reader.Defs

/-! Opt-in IPC V5 files for nullable mixed Decimal128. Bind the matching schemas once.
Only absence of the RecordBatch compression table selects plain. A present
table defaults to LZ4_FRAME. ZSTD requires tag 1. -/

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch

open Temporal
open Arrow hiding Limits
open Date64.Mixed.Dispatch (Limits Codec probe)

@[expose] public section

inductive BlockError where
  | probe (cause : MixedDay.Dispatch.Error)
  | plain (cause : Mixed.Error)
  | compressed (cause : Compressed.Error)
  | precision (position : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | index (cause : File.Error)
  | record (ordinal : Nat) (cause : BlockError)
  deriving DecidableEq, Repr

/-- Use the checked index binding and the compressed record decoder's
preflight, expansion and column fold. Expansion checks the declared
length against the original indexed body slice. -/
def readCompressed (limits : Limits) (input : KBytes) (ix : File.Index) (prior : Nat)
    (b : FileBlock) (c : Date64.Mixed.Compressed.Codec) : Except Compressed.Error Mixed.Result := do
  let obs := limits.observation
  let body ← (Arrow.readBody obs.ipc input (b.offset + b.metadataLength) b.bodyLength).mapError (.mixed ∘ .ipc)
  let m ← (BodyCompression.readMetadataWith c.tag obs.ipc (ix.fields.map Compressed.descriptor)
    (DateFile.metadataSlice input b)).mapError (.compression ∘ .metadata)
  if m.bodyLength > obs.ipc.bodyBytes then throw (.mixed (.ipc (.limit .bodyBytes)))
  (Body.checkBudget obs ix.fields.length (prior + m.batch.rowCount)).mapError (.mixed ∘ .ipc)
  let parts ← (Date64.Mixed.Compressed.expand limits c m.bodyLength body m.batch.buffers).mapError .compression
  (Compressed.readPacked obs ix.fields m.batch parts).mapError .mixed

def readWith (limits : Limits) (input : KBytes) (ix : File.Index) (prior : Nat) (b : FileBlock) :
    Codec → Except BlockError Mixed.Result
  | .plain => (File.readBlock limits.observation input ix prior b).mapError .plain
  | .lz4 => (readCompressed limits input ix prior b .lz4).mapError .compressed
  | .zstd => (readCompressed limits input ix prior b .zstd).mapError .compressed

def readBlock (limits : Limits) (input : KBytes) (ix : File.Index) (prior : Nat) (b : FileBlock) :
    Except BlockError Mixed.Result :=
  (probe limits.observation.ipc input b).mapError .probe >>= readWith limits input ix prior b

end

private def checkError : Mixed.CheckedError → BlockError
  | .physical e => .plain e
  | .precision j => .precision j

/-- All codec paths finish physical decoding before checking any coefficients.
Only visit after schema admission bounds every precision. -/
private def visit (mode : File.Mode) (limits : Limits) (input : KBytes) (ix : File.Index)
    (prior : Nat) (b : FileBlock) : Except BlockError Mixed.Result := do
  let y ← readBlock limits input ix prior b
  match mode with
  | .physical => return y
  | .checked =>
    (Mixed.check 0 y.columns).mapError checkError
    return y

/-- Charge rows and cells across records. Codec and byte budgets reset at each block. -/
private def readBlocks (mode : File.Mode) (limits : Limits) (input : KBytes) (ix : File.Index) :
    Nat → Nat → List FileBlock → Except Error (List Mixed.Result)
  | _, _, [] => .ok []
  | i, prior, b :: bs => do
    let batch ← (visit mode limits input ix prior b).mapError (.record i)
    let rest ← readBlocks mode limits input ix (i + 1) (prior + batch.rowCount) bs
    return batch :: rest

/-- Validate the whole index. Probe and budget only the selected record. -/
public def readAt (mode : File.Mode) (limits : Limits) (input : KBytes) (i : Nat) : Except Error (Option Mixed.Result) := do
  let ix ← (File.readIndex limits.observation.ipc input).mapError .index
  ix.blocks[i]?.mapM fun b => (visit mode limits input ix 0 b).mapError (.record i)

/-- Preserve every cut in footer order and accumulate rows and cells. -/
public def read (mode : File.Mode) (limits : Limits) (input : KBytes) : Except Error File.Table := do
  let ix ← (File.readIndex limits.observation.ipc input).mapError .index
  let batches ← readBlocks mode limits input ix 0 0 ix.blocks
  return ⟨ix.fields, batches⟩

end Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch
