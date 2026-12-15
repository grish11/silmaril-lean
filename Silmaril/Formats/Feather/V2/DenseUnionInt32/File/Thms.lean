module

public import Silmaril.Formats.Feather.V2.DenseUnionInt32.File.Defs
import Silmaril.Formats.Feather.V2.DenseUnionInt32.Thms
import Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.File.Index
import Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.File.Block
import Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.File.Traversal

/-! Indexed and ordered uncompressed readback under independent index
evidence. Both copies use the same [Union](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L148-L157)
profile. Dense mode, both explicit distinct codes and all three nullable
flags are required. The [V5 layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L860-L889)
has no parent bitmap. A selected null retains its arm and offset.
The converses cover visited blocks, without inverting arbitrary schemas. -/

public section

namespace Silmaril.Formats.Feather.V2.DenseUnionInt32.File

open Arrow (FileBlock Limits)
open Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.DenseUnionInt32 (Field Batch)
open Silmaril.Formats.Feather.V2.ListInt32.File (Budget)

variable {ipc : Limits} {input : KBytes} {ix : Index} {limits : Stream.Limits}
  {i p c : Nat} {b : FileBlock} {batch : Batch}

/-- Original nullable nested field and ordered file block vector. -/
theorem read_footer {s : KBytes} (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.read_footer w

/-- Both code positions and all three names must match even with no records. -/
theorem index_eq {f : Field} (w : IndexLayout ipc input ix f) :
    readIndex ipc input = if f ≠ ix.field then .error .schemaMismatch else .ok ix :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.index_eq w

/-- Incomplete global coverage rejects every lookup before any payload check. -/
theorem coverage_error (w : IndexPrefix limits.ipc input ix) (before : 8 ≤ w.span.start)
    (gap : ¬ Arrow.FileReader.BlocksFit w.span.start (16 + w.schemaSize) ix.blocks) (i : Nat) :
    readAt limits input i = .error (.ipc (.malformed .batchLayout)) ∧
      read limits input = .error (.ipc (.malformed .batchLayout)) :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.coverage_error w before gap i

/-- The exact end of each original record, even when its row count is zero. -/
theorem BlockAt.next {f : Field} (w : BlockAt ipc f input b batch) :
    batch.offset + 8 + batch.metadataSize + batch.bodyLength = b.endOffset := by
  unfold FileBlock.endOffset
  rw [w.2.1, Nat.add_assoc b.offset 8, w.2.2.1, w.2.2.2.1]

/-- The declared node lengths and ordered slots belong to the
original frame. The count includes every slot in both arms. -/
theorem BlockAt.payload {f : Field} {size : Nat} {l : Layout}
    (w : BlockAt limits.ipc f input b batch)
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    batch.rows.length = l.parent.length ∧ batch.childCount = l.childCount ∧
      RowsAt f l (input.slice (b.offset + b.metadataLength) b.bodyLength) batch.rows :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.payload w fr sz

/-- Bind a selected slot to its original code, signed offset and child word. -/
theorem BlockAt.selected {f : Field} {size : Nat} {l : Layout} {r : Row}
    (w : BlockAt limits.ipc f input b batch)
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength)
    (pos : batch.rows[i]? = some r) :
    let body := input.slice (b.offset + b.metadataLength) b.bodyLength
    (Arrow.Body.sliceBuffer body l.ids).readLE i 1 = some (f.code r.arm) ∧
    (Arrow.Body.sliceBuffer body l.offsets).readLE (4 * i) 4 = some r.offset ∧ r.offset < 2^31 ∧
    r.offset < (match r.arm with | .left => l.left | .right => l.right).length ∧
    Arrow.Body.CellWire (l.child body r.arm) r.offset (r.value.map Arrow.Value.int32) :=
  DenseUnionInt32.selected (w.payload fr sz).2.2 pos

/-- Matching physical extents expose the record result, including payload errors. -/
theorem block_eq {f : Field} {size : Nat} {l : Layout}
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    readBlock limits f input p c b = readRecord limits f input p c b.offset :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.block_eq fr sz

/-- Exact acceptance of a visited block, including Message lengths. -/
theorem block_iff {f : Field} (wf : input.wf = true) :
    readBlock limits f input p c b = .ok batch ↔
      BlockAt limits.ipc f input b batch ∧ Budget limits (p + batch.rows.length) (c + batch.childCount) :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.block_iff wf

/-- No payload evidence is needed when the ordinal is absent. -/
theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.absent_iff w

/-- Only the selected payload must fit fresh parent and child limits. -/
theorem indexed_iff (w : IndexAt limits.ipc input ix)
    (pos : ix.blocks[i]? = some b) (batch : Batch) :
    readAt limits input i = .ok (some batch) ↔
      BlockAt limits.ipc ix.field input b batch ∧ Budget limits batch.rows.length batch.childCount :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.indexed_iff w pos batch

/-- One native batch per original block, including empty batches.
The cumulative child budget counts both complete arms, including unused slots. -/
theorem whole_iff (w : IndexAt limits.ipc input ix) (out : Observed) :
    read limits input = .ok out ↔ out.field = ix.field ∧
      List.Forall₂ (BlockAt limits.ipc ix.field input) ix.blocks out.batches ∧
      Budget limits (parents out.batches) (children out.batches) :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.whole_iff w out

/-- Every ordinal agrees with the ordered whole-file result. -/
theorem read_indexed (w : IndexAt limits.ipc input ix) {out : Observed}
    (h : read limits input = .ok out) :
    readAt limits input i = .ok out.batches[i]? :=
  Proofs.Formats.Feather.V2.DenseUnionInt32.File.read_indexed w h

end Silmaril.Formats.Feather.V2.DenseUnionInt32.File
