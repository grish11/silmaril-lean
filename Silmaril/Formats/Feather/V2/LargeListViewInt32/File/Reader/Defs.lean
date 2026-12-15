module

public import Silmaril.Formats.Feather.V2.ListInt32.File.Reader.Defs
public import Silmaril.Formats.Feather.V2.LargeListViewInt32.Reader.Defs
import all Silmaril.Formats.Feather.V2.LargeListViewInt32.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

/-! Opt-in uncompressed little-endian IPC V5 file traversal of one nullable
LargeListView with a nullable signed Int32 child. -/

namespace Silmaril.Formats.Feather.V2.LargeListViewInt32.File

open Arrow (FileBlock Limits)
open Arrow.ListInt32 hiding Field readSchema
open V2.ListViewInt32 (visible)
open V2.ListInt32.File (Error bodyLength)

public structure Index where
  field : Field
  blocks : List FileBlock
  deriving DecidableEq, Repr

private def footerField (ipc : Limits) (s : KBytes) (t : Arrow.Table) : Except Arrow.Error Field := do
  let (_, fields) ← Arrow.schemaWith { ipc with fields := min 1 ipc.fields } s t
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (nested s)
  let [f] := fields | throw (.unsupported .nested)
  return f

public def readFooter (ipc : Limits) (s : KBytes) : Except Arrow.Error Index := do
  let (f, blocks) ← Arrow.fileFooterWith ipc s (footerField ipc s)
  return ⟨f, blocks⟩

@[expose] public section

structure Observed where
  field : Field
  batches : List Batch
  deriving DecidableEq, Repr

/-- Compare both parent and child names across the two schema copies.
Both type and nullability checks run even when there are no records. -/
def readIndex (ipc : Limits) (input : KBytes) : Except Error Index := do
  let span ← (Arrow.FileReader.readFooterSpan ipc input).mapError .ipc
  let ix ← (readFooter ipc (input.slice span.start span.length)).mapError .ipc
  let env ← (Arrow.readEnvelope ipc input 8).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .schemaOrder))
  if ¬ Arrow.FileReader.BlocksFit span.start (16 + size) ix.blocks then throw (.ipc (.malformed .batchLayout))
  let marker ← (Arrow.readEnvelope ipc input (span.start - 8)).mapError .ipc
  let .eos := marker | throw (.ipc (.malformed .trailingBytes))
  let field ← (LargeListViewInt32.readSchema ipc (input.slice 16 size)).mapError .ipc
  if field ≠ ix.field then throw .schemaMismatch
  return ix

/-- Match both extents before the record payload can be visited. -/
def readBlock (limits : Stream.Limits) (available : Nat) (field : Field) (input : KBytes)
    (parents children : Nat) (b : FileBlock) : Except Stream.BatchError Batch := do
  let env ← (Arrow.readEnvelope limits.ipc input b.offset).mapError .envelope
  let .metadata size := env | throw .expectedRecord
  if 8 + size ≠ b.metadataLength then throw (.metadata (.malformed .metadataLength))
  let n ← (bodyLength limits.ipc (input.slice (b.offset + 8) size)).mapError .metadata
  if n ≠ b.bodyLength then throw (.metadata (.malformed .bodyLength))
  readRecord limits available field input parents children b.offset

/-- Subtract only a charge already checked by readRecord. The remaining
visible allowance is independent of physical child storage. -/
def readBlocks (limits : Stream.Limits) (field : Field) (input : KBytes) :
    Nat → Nat → Nat → Nat → List FileBlock → Except Error (List Batch)
  | _, _, _, _, [] => .ok []
  | available, i, parents, children, b :: bs => do
    let first ← (readBlock limits available field input parents children b).mapError (.record i)
    let rest ← readBlocks limits field input (available - visible first.decoded.views) (i + 1)
      (parents + first.decoded.rows.length) (children + first.childCount) bs
    return first :: rest

/-- Validate the whole index, then visit only the selected block with
fresh parent, physical child and visible-slot allowances. -/
def readAt (limits : Stream.Limits) (available : Nat) (input : KBytes) (i : Nat) :
    Except Error (Option Batch) := do
  let ix ← readIndex limits.ipc input
  ix.blocks[i]?.mapM fun b => (readBlock limits available ix.field input 0 0 b).mapError (.record i)

/-- The per-message IPC caps stay fixed. Each record checks the remaining
logical and physical allowances before materializing its lists. -/
def read (limits : Stream.Limits) (available : Nat) (input : KBytes) : Except Error Observed := do
  let ix ← readIndex limits.ipc input
  return ⟨ix.field, ← readBlocks limits ix.field input available 0 0 0 ix.blocks⟩

end
end Silmaril.Formats.Feather.V2.LargeListViewInt32.File
