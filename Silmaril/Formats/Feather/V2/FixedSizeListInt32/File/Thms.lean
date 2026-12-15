module

public import Silmaril.Formats.Feather.V2.FixedSizeListInt32.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.File.Index
import Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.File.Block
import Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.File.Traversal

/-! Exact uncompressed file readback under independent index evidence.
The [fixed-size layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L733-L765)
reserves the same width for every parent. The native profile requires
exactly rows × width slots in the child node. The value descriptor may
contain extra bytes but must cover every word, even under either mask.
The converses cover visited blocks under the stated index evidence. -/

public section

namespace Silmaril.Formats.Feather.V2.FixedSizeListInt32.File

open Arrow (FileBlock Limits)
open Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.FixedSizeListInt32 (Field)
open Silmaril.Formats.Feather.V2.ListInt32.File (Budget parents children)

variable {ipc : Limits} {input : KBytes} {ix : Index} {limits : Stream.Limits}
  {i p c : Nat} {b : FileBlock} {batch : Stream.Batch}

/-- Original nullable nested field and ordered file block vector. -/
theorem read_footer {s : KBytes} (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.read_footer w

/-- Both names and the size must match, even with no records.
Omitted and explicit zero decode to the same size. -/
theorem index_eq {f : Field} (w : IndexLayout ipc input ix f) :
    readIndex ipc input = if f ≠ ix.field then .error .schemaMismatch else .ok ix :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.index_eq w

/-- The native next offset is the end of the indexed padded extent. -/
theorem BlockAt.next {width : Nat} (w : BlockAt ipc width input b batch) : batch.next = b.endOffset := by
  unfold Stream.Batch.next FileBlock.endOffset
  rw [w.1, Nat.add_assoc b.offset 8, w.2.1, w.2.2.1]

/-- The count is independent of the parent and child validity bits. -/
theorem BlockAt.count_eq {width : Nat} (w : BlockAt ipc width input b batch) :
    batch.childCount = batch.rows.length * width :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.count_eq w

/-- Matching physical extents expose the record result, including payload errors. -/
theorem block_eq {f : Field} {size : Nat} {l : Layout}
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    readBlock limits f input p c b = readRecord limits f input p c b.offset :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.block_eq fr sz

/-- Exact acceptance of a visited block, including Message lengths. -/
theorem block_iff {f : Field} (wf : input.wf = true) :
    readBlock limits f input p c b = .ok batch ↔
      BlockAt limits.ipc f.listSize input b batch ∧ Budget limits (p + batch.rows.length) (c + batch.childCount) :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.block_iff wf

/-- No payload evidence is needed when the ordinal is absent. -/
theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.absent_iff w

/-- Only the selected payload must fit fresh parent and child limits. -/
theorem indexed_iff (w : IndexAt limits.ipc input ix)
    (pos : ix.blocks[i]? = some b) (f : Field) (batch : Stream.Batch) :
    readAt limits input i = .ok (some (f, batch)) ↔ f = ix.field ∧
      BlockAt limits.ipc ix.field.listSize input b batch ∧ Budget limits batch.rows.length batch.childCount :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.indexed_iff w pos f batch

/-- One native batch per original block, including empty batches.
The cumulative child budget counts all slots, visible or hidden. -/
theorem whole_iff (w : IndexAt limits.ipc input ix) (out : Observed) :
    read limits input = .ok out ↔ out.field = ix.field ∧
      List.Forall₂ (BlockAt limits.ipc ix.field.listSize input) ix.blocks out.batches ∧
      Budget limits (parents out.batches) (children out.batches) :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.whole_iff w out

/-- Cumulative physical child count, including every hidden span. -/
theorem total_count {width : Nat} {bs : List FileBlock} {xs : List Stream.Batch}
    (w : List.Forall₂ (BlockAt ipc width input) bs xs) :
    children xs = parents xs * width :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.total_count w

/-- Every ordinal agrees with the ordered whole-file result. -/
theorem read_indexed (w : IndexAt limits.ipc input ix) {out : Observed}
    (h : read limits input = .ok out) :
    readAt limits input i = .ok (out.batches[i]?.map fun b => (out.field, b)) :=
  Proofs.Formats.Feather.V2.FixedSizeListInt32.File.read_indexed w h

end Silmaril.Formats.Feather.V2.FixedSizeListInt32.File
