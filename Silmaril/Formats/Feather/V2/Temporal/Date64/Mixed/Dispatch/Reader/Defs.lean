module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Reader.Defs

/-! Opt-in heterogeneous IPC V5 files. Bind the matching schemas once.
The optional BodyCompression table belongs to the visited RecordBatch. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch

open Arrow

abbrev Limits := MixedDay.Dispatch.Limits
abbrev Codec := MixedDay.Dispatch.Codec

inductive BlockError where
  | probe (cause : MixedDay.Dispatch.Error)
  | plain (cause : Mixed.Error)
  | compressed (cause : Compressed.Error)
  deriving DecidableEq, Repr

inductive Error where
  | index (cause : File.Error)
  | record (ordinal : Nat) (cause : BlockError)
  deriving DecidableEq, Repr

/-- Match the indexed metadata extent before probing its codec. Only an
absent compression table selects plain. A present table defaults to LZ4. -/
def probe (ipc : Arrow.Limits) (input : KBytes) (b : FileBlock) : Except MixedDay.Dispatch.Error Codec := do
  let env ← (readEnvelope ipc input b.offset).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .metadataLength))
  if 8 + size ≠ b.metadataLength then throw (.ipc (.malformed .metadataLength))
  MixedDay.Dispatch.readCodec ipc (DateFile.metadataSlice input b)

/-- Use the checked index binding and the compressed record decoder's
preflight, expansion and column fold. Expansion checks the declared
length against the original indexed body slice. -/
def readCompressed (limits : Limits) (input : KBytes) (ix : File.Index) (prior : Nat)
    (b : FileBlock) (c : Compressed.Codec) : Except Compressed.Error Mixed.Result := do
  let obs := limits.observation
  let body ← (readBody obs.ipc input (b.offset + b.metadataLength) b.bodyLength).mapError (.mixed ∘ .ipc)
  let m ← (BodyCompression.readMetadataWith c.tag obs.ipc (ix.fields.map Compressed.descriptor)
    (DateFile.metadataSlice input b)).mapError .metadata
  if m.bodyLength > obs.ipc.bodyBytes then throw (.mixed (.ipc (.limit .bodyBytes)))
  (Body.checkBudget obs ix.fields.length (prior + m.batch.rowCount)).mapError (.mixed ∘ .ipc)
  let parts ← Compressed.expand limits c m.bodyLength body m.batch.buffers
  (Compressed.readPacked obs ix.schema ix.fields m.batch parts).mapError .mixed

def readWith (limits : Limits) (input : KBytes) (ix : File.Index) (prior : Nat) (b : FileBlock) :
    Codec → Except BlockError Mixed.Result
  | .plain => (File.readBlock limits.observation input ix prior b).mapError .plain
  | .lz4 => (readCompressed limits input ix prior b .lz4).mapError .compressed
  | .zstd => (readCompressed limits input ix prior b .zstd).mapError .compressed

def readBlock (limits : Limits) (input : KBytes) (ix : File.Index) (prior : Nat) (b : FileBlock) :
    Except BlockError Mixed.Result :=
  (probe limits.observation.ipc input b).mapError .probe >>= readWith limits input ix prior b

def readBlocks (limits : Limits) (input : KBytes) (ix : File.Index) :
    Nat → Nat → List FileBlock → Except Error (List Mixed.Result)
  | _, _, [] => .ok []
  | i, prior, b :: bs => do
    let batch ← (readBlock limits input ix prior b).mapError (.record i)
    let rest ← readBlocks limits input ix (i + 1) (prior + batch.rowCount) bs
    return batch :: rest

/-- Validate the whole index. Probe and budget only the selected record. -/
def readAt (limits : Limits) (input : KBytes) (i : Nat) : Except Error (Option Mixed.Result) := do
  let ix ← (File.readIndex limits.observation.ipc input).mapError .index
  ix.blocks[i]?.mapM fun b => (readBlock limits input ix 0 b).mapError (.record i)

/-- Preserve every cut in footer order and accumulate rows and cells. -/
def read (limits : Limits) (input : KBytes) : Except Error File.Table := do
  let ix ← (File.readIndex limits.observation.ipc input).mapError .index
  let batches ← readBlocks limits input ix 0 0 ix.blocks
  return ⟨ix.schema, batches⟩

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch
