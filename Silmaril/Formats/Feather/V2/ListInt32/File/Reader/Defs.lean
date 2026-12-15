module

public import Silmaril.Formats.Arrow.FileReader.Defs
public import Silmaril.Formats.Arrow.ListInt32.Stream.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in uncompressed V5 file traversal for one nullable List of
nullable signed Int32. The returned batches are native IPC observations. -/

namespace Silmaril.Formats.Feather.V2.ListInt32.File

open Arrow (FileBlock Limits)
open Arrow.ListInt32

public structure Index where
  field : Field
  blocks : List FileBlock
  deriving DecidableEq, Repr

private def footerField (ipc : Limits) (s : KBytes) (t : Arrow.Table) : Except Arrow.Error Field := do
  let (_, fields) ← Arrow.schemaWith { ipc with fields := min 1 ipc.fields } s t
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (Arrow.listInt32Field true s)
  let [f] := fields | throw (.unsupported .nested)
  return f

public def readFooter (ipc : Limits) (s : KBytes) : Except Arrow.Error Index := do
  let (f, blocks) ← Arrow.fileFooterWith ipc s (footerField ipc s)
  return ⟨f, blocks⟩

/-- Bind the Message body extent before the native reader can touch a
payload. The node and buffer vectors are parsed only by Stream.readRecord. -/
public def bodyLength (ipc : Limits) (s : KBytes) : Except Arrow.Error Nat := do
  let (_, _, n) ← Arrow.messageParts { ipc with fields := min 2 ipc.fields } s
  return n

@[expose] public section

inductive Error where
  | ipc (cause : Arrow.Error)
  | schemaMismatch
  | record (ordinal : Nat) (cause : Stream.BatchError)
  deriving DecidableEq, Repr

/-- Both parsers check the fixed types and nullability. Equality of the
normalized fields then compares the parent and child names. -/
def readIndex (ipc : Limits) (input : KBytes) : Except Error Index := do
  let span ← (Arrow.FileReader.readFooterSpan ipc input).mapError .ipc
  let ix ← (readFooter ipc (input.slice span.start span.length)).mapError .ipc
  let env ← (Arrow.readEnvelope ipc input 8).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .schemaOrder))
  if ¬ Arrow.FileReader.BlocksFit span.start (16 + size) ix.blocks then throw (.ipc (.malformed .batchLayout))
  let marker ← (Arrow.readEnvelope ipc input (span.start - 8)).mapError .ipc
  let .eos := marker | throw (.ipc (.malformed .trailingBytes))
  let field ← (Arrow.ListInt32.readSchema ipc (input.slice 16 size)).mapError .ipc
  if field ≠ ix.field then throw .schemaMismatch
  return ix

def readBlock (limits : Stream.Limits) (input : KBytes) (parents children : Nat) (b : FileBlock) :
    Except Stream.BatchError Stream.Batch := do
  let env ← (Arrow.readEnvelope limits.ipc input b.offset).mapError .envelope
  let .metadata size := env | throw .expectedRecord
  if 8 + size ≠ b.metadataLength then throw (.metadata (.malformed .metadataLength))
  let n ← (bodyLength limits.ipc (input.slice (b.offset + 8) size)).mapError .metadata
  if n ≠ b.bodyLength then throw (.metadata (.malformed .bodyLength))
  Stream.readRecord limits input parents children b.offset size

def readBlocks (limits : Stream.Limits) (input : KBytes) :
    Nat → Nat → Nat → List FileBlock → Except Error (List Stream.Batch)
  | _, _, _, [] => .ok []
  | i, parents, children, b :: bs => do
    let first ← (readBlock limits input parents children b).mapError (.record i)
    let rest ← readBlocks limits input (i + 1) (parents + first.rows.length) (children + first.childCount) bs
    return first :: rest

/-- Validate the entire index and marker. Visit only the selected block,
with both counters initially zero. -/
def readAt (limits : Stream.Limits) (input : KBytes) (i : Nat) :
    Except Error (Option (Field × Stream.Batch)) := do
  let ix ← readIndex limits.ipc input
  ix.blocks[i]?.mapM fun b => do
    let batch ← (readBlock limits input 0 0 b).mapError (.record i)
    return (ix.field, batch)

/-- Charge every physical child slot including spans under null parents. -/
def read (limits : Stream.Limits) (input : KBytes) : Except Error Stream.Observed := do
  let ix ← readIndex limits.ipc input
  return ⟨ix.field, ← readBlocks limits input 0 0 0 ix.blocks⟩

end
end Silmaril.Formats.Feather.V2.ListInt32.File
