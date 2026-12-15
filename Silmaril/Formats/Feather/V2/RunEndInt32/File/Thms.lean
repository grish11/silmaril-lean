module

public import Silmaril.Formats.Feather.V2.RunEndInt32.File.Defs
import Silmaril.Formats.Feather.V2.RunEndInt32.Thms
import Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.File.Index
import Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.File.Block
import Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.File.Traversal

/-! Bounded uncompressed little-endian V5 file readback. The
[RunEndEncoded layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1095-L1128)
has a logical parent height and two physical child lengths. Each
unsliced record starts at zero and ends at its exact logical height.
Admission counts rows and physical slots. These counts do not bound
peak allocation. File converses require the independent original index. -/

public section

namespace Silmaril.Formats.Feather.V2.RunEndInt32.File

open Arrow (FileBlock Limits)
open Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.RunEndInt32 (Field Batch)
open Silmaril.Formats.Feather.V2.ListInt32.File (Budget)

variable {ipc : Limits} {input : KBytes} {ix : Index} {limits : Stream.Limits}
  {i p c : Nat} {b : FileBlock} {batch : Batch}

/-- Original nullable nested field and ordered file block vector. -/
theorem read_footer {s : KBytes} (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.read_footer w

/-- Both copies check the required run_ends and nullable values fields
in order. The parent names must agree even with no records. -/
theorem index_eq {f : Field} (w : IndexLayout ipc input ix f) :
    readIndex ipc input = if f ≠ ix.field then .error .schemaMismatch else .ok ix :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.index_eq w

/-- Incomplete global coverage rejects every lookup before any payload check. -/
theorem coverage_error (w : IndexPrefix limits.ipc input ix) (before : 8 ≤ w.span.start)
    (gap : ¬ Arrow.FileReader.BlocksFit w.span.start (16 + w.schemaSize) ix.blocks) (i : Nat) :
    readAt limits input i = .error (.ipc (.malformed .batchLayout)) ∧
      read limits input = .error (.ipc (.malformed .batchLayout)) :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.coverage_error w before gap i

/-- The exact end of each original record, even when its row count is zero. -/
theorem BlockAt.next {f : Field} (w : BlockAt ipc f input b batch) :
    batch.offset + 8 + batch.metadataSize + batch.bodyLength = b.endOffset := by
  unfold FileBlock.endOffset
  rw [w.2.1, Nat.add_assoc b.offset 8, w.2.2.1, w.2.2.2.1]

/-- The declared node lengths, physical runs and expanded rows belong to the
original frame. Both child arrays include every physical run. -/
theorem BlockAt.payload {f : Field} {size : Nat} {l : Layout}
    (w : BlockAt limits.ipc f input b batch)
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    batch.decoded.rows.length = l.parent.length ∧ batch.childCount = l.childCount ∧
      RowsAt l (input.slice (b.offset + b.metadataLength) b.bodyLength) batch.decoded :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.payload w fr sz

/-- Row indices are local to this block. A null run gives some none,
and an absent row gives none. -/
theorem BlockAt.selected {f : Field} (w : BlockAt ipc f input b batch) (i : Nat) :
    batch.decoded.rows[i]? = (batch.decoded.runs.find? (fun r => i < r.endIndex)).map Run.value := by
  obtain ⟨_, _, _, _, _, _, _, rows⟩ := w
  exact RunEndInt32.selected rows i

/-- Charge two complete slots per physical run, including a null-valued run. -/
theorem BlockAt.cost {f : Field} (w : BlockAt ipc f input b batch) :
    batch.childCount = 2 * batch.decoded.runs.length :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.cost w

/-- The cumulative child charge is twice the run count across all cuts. -/
theorem children_eq {f : Field} {bs : List FileBlock} {xs : List Batch}
    (w : List.Forall₂ (BlockAt ipc f input) bs xs) :
    children xs = 2 * runCount xs :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.children_eq w

/-- Matching physical extents expose the record result, including payload errors. -/
theorem block_eq {f : Field} {size : Nat} {l : Layout}
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    readBlock limits f input p c b = readRecord limits f input p c b.offset :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.block_eq fr sz

/-- Exact acceptance of a visited block, including Message lengths. -/
theorem block_iff {f : Field} (wf : input.wf = true) :
    readBlock limits f input p c b = .ok batch ↔
      BlockAt limits.ipc f input b batch ∧ Budget limits (p + batch.decoded.rows.length) (c + batch.childCount) :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.block_iff wf

/-- No payload evidence is needed when the ordinal is absent. -/
theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.absent_iff w

/-- Only the selected payload must fit fresh parent and child limits. -/
theorem indexed_iff (w : IndexAt limits.ipc input ix)
    (pos : ix.blocks[i]? = some b) (batch : Batch) :
    readAt limits input i = .ok (some batch) ↔
      BlockAt limits.ipc ix.field input b batch ∧ Budget limits batch.decoded.rows.length batch.childCount :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.indexed_iff w pos batch

/-- One native batch per original block, including empty batches.
The cumulative child budget counts both complete arrays, including masked words. -/
theorem whole_iff (w : IndexAt limits.ipc input ix) (out : Observed) :
    read limits input = .ok out ↔ out.field = ix.field ∧
      List.Forall₂ (BlockAt limits.ipc ix.field input) ix.blocks out.batches ∧
      Budget limits (parents out.batches) (children out.batches) :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.whole_iff w out

/-- Every ordinal agrees with the ordered whole-file result. -/
theorem read_indexed (w : IndexAt limits.ipc input ix) {out : Observed}
    (h : read limits input = .ok out) :
    readAt limits input i = .ok out.batches[i]? :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.read_indexed w h

/-- Stop before expanding the next block. Besides the full index, only the
prefix payloads and the failing block's original frame, metadata and extent
are required. No payload witness is needed for that block or the suffix. -/
theorem row_limit (w : IndexAt limits.ipc input ix)
    {front rest : List FileBlock} {xs : List Batch} {b : FileBlock}
    (cut : ix.blocks = front ++ b :: rest)
    (wire : List.Forall₂ (BlockAt limits.ipc ix.field input) front xs)
    (cap : Budget limits (parents xs) (children xs))
    {size : Nat} {l : Layout} (fr : FrameAt limits input b.offset size b.bodyLength l)
    (sz : 8 + size = b.metadataLength) (short : limits.totalRows < parents xs + l.parent.length) :
    read limits input = .error (.record front.length .rowLimit) :=
  Proofs.Formats.Feather.V2.RunEndInt32.File.row_limit w cut wire cap fr sz short

end Silmaril.Formats.Feather.V2.RunEndInt32.File
