module

public import Silmaril.Formats.Feather.V2.ListInt32.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.ListInt32.File.Index
import Silmaril.Proofs.Formats.Feather.V2.ListInt32.File.Block
import Silmaril.Proofs.Formats.Feather.V2.ListInt32.File.Traversal

/-! Exact uncompressed file readback under independent index evidence.
The [List layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L556)
permits nonempty segments under null parents. Native RowsWire additionally
requires exactly n + 1 signed offsets from zero to the full child count,
even for zero rows. A present empty list and a null list are distinct.
These laws invert visited records, without inverting arbitrary schemas. -/

public section

namespace Silmaril.Formats.Feather.V2.ListInt32.File

open Arrow (FileBlock Limits)
open Arrow.ListInt32

variable {ipc : Limits} {input : KBytes} {ix : Index} {limits : Stream.Limits}
  {i p c : Nat} {b : FileBlock} {batch : Stream.Batch}

/-- Original nullable nested field and ordered file block vector. -/
theorem read_footer {s : KBytes} (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix :=
  Proofs.Formats.Feather.V2.ListInt32.File.read_footer w

/-- Either normalized name can cause a mismatch, even with no records. -/
theorem index_eq {f : Field} (w : Layout ipc input ix f) :
    readIndex ipc input = if f ≠ ix.field then .error .schemaMismatch else .ok ix :=
  Proofs.Formats.Feather.V2.ListInt32.File.index_eq w

/-- The native next offset is the end of the indexed padded extent. -/
theorem BlockAt.next (w : BlockAt ipc input b batch) : batch.next = b.endOffset := by
  unfold Stream.Batch.next FileBlock.endOffset
  rw [w.1, Nat.add_assoc b.offset 8, w.2.1, w.2.2.1]

/-- Exact acceptance of a visited block, including Message lengths. -/
theorem block_iff (wf : input.wf = true) :
    readBlock limits input p c b = .ok batch ↔
      BlockAt limits.ipc input b batch ∧ Budget limits (p + batch.rows.length) (c + batch.childCount) :=
  Proofs.Formats.Feather.V2.ListInt32.File.block_iff wf

/-- No payload evidence is needed when the ordinal is absent. -/
theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.ListInt32.File.absent_iff w

/-- Only the selected payload must fit fresh parent and child limits. -/
theorem indexed_iff (w : IndexAt limits.ipc input ix)
    (pos : ix.blocks[i]? = some b) (f : Field) (batch : Stream.Batch) :
    readAt limits input i = .ok (some (f, batch)) ↔ f = ix.field ∧
      BlockAt limits.ipc input b batch ∧ Budget limits batch.rows.length batch.childCount :=
  Proofs.Formats.Feather.V2.ListInt32.File.indexed_iff w pos f batch

/-- One native batch per original block, including empty batches.
The cumulative child budget counts all slots, visible or hidden. -/
theorem whole_iff (w : IndexAt limits.ipc input ix) (out : Stream.Observed) :
    read limits input = .ok out ↔ out.field = ix.field ∧
      List.Forall₂ (BlockAt limits.ipc input) ix.blocks out.batches ∧
      Budget limits (parents out.batches) (children out.batches) :=
  Proofs.Formats.Feather.V2.ListInt32.File.whole_iff w out

/-- Every ordinal agrees with the ordered whole-file result. -/
theorem read_indexed (w : IndexAt limits.ipc input ix) {out : Stream.Observed}
    (h : read limits input = .ok out) :
    readAt limits input i = .ok (out.batches[i]?.map fun b => (out.field, b)) :=
  Proofs.Formats.Feather.V2.ListInt32.File.read_indexed w h

end Silmaril.Formats.Feather.V2.ListInt32.File
