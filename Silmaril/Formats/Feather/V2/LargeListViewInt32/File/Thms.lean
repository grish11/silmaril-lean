module

public import Silmaril.Formats.Feather.V2.LargeListViewInt32.File.Defs
import Silmaril.Formats.Feather.V2.LargeListViewInt32.Thms
import Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32.File.Index
import Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32.File.Block
import Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32.File.Traversal

/-! Bounded little-endian uncompressed V5 LargeListView<Int32> files.
The native trace keeps every record, physical child array and original
view. The visible-slot cap includes every repeated selection. IPC caps
apply separately to each message. The counts give no peak memory bound.
File converses require an independently witnessed original index. -/

public section

namespace Silmaril.Formats.Feather.V2.LargeListViewInt32.File

open ListViewInt32 (Layout View FrameAt logical visible materialized)
open Arrow (FileBlock Limits)
open Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.LargeListViewInt32 (Field Batch)
open Silmaril.Formats.Feather.V2.ListInt32.File (Budget)

variable {ipc : Limits} {input : KBytes} {ix : Index} {limits : Stream.Limits}
  {i p c available : Nat} {b : FileBlock} {batch : Batch}

/-- Original nullable nested field and ordered file block vector. -/
theorem read_footer {s : KBytes} (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.read_footer w

/-- Compare both field names after checking the tag, child type and
nullable flags in both schema copies, even when the index is empty. -/
theorem index_eq {f : Field} (w : IndexLayout ipc input ix f) :
    readIndex ipc input = if f ≠ ix.field then .error .schemaMismatch else .ok ix :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.index_eq w

/-- Incomplete global coverage rejects every lookup before any payload check. -/
theorem coverage_error (w : IndexPrefix limits.ipc input ix) (before : 8 ≤ w.span.start)
    (gap : ¬ Arrow.FileReader.BlocksFit w.span.start (16 + w.schemaSize) ix.blocks) (i : Nat) :
    readAt limits available input i = .error (.ipc (.malformed .batchLayout)) ∧
      read limits available input = .error (.ipc (.malformed .batchLayout)) :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.coverage_error w before available gap i

/-- The exact end of each original record, even when its row count is zero. -/
theorem BlockAt.next {f : Field} (w : BlockAt ipc f input b batch) :
    batch.offset + 8 + batch.metadataSize + batch.bodyLength = b.endOffset := by
  unfold FileBlock.endOffset
  rw [w.2.1, Nat.add_assoc b.offset 8, w.2.2.1, w.2.2.2.1]

/-- Bind the exact original view and child arrays to the named block. -/
theorem BlockAt.payload {f : Field} {size : Nat} {l : Layout}
    (w : BlockAt limits.ipc f input b batch)
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    batch.decoded.rows.length = l.parent.length ∧ batch.childCount = l.child.length ∧
      RowsAt l (input.slice (b.offset + b.metadataLength) b.bodyLength) batch.decoded :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.payload w fr sz

/-- The slot at an original ordinal uses that record's own child array.
A null view yields some none. A present empty view yields some (some []). -/
theorem BlockAt.selected {f : Field} (w : BlockAt ipc f input b batch) (i : Nat) :
    batch.decoded.rows[i]? = batch.decoded.views[i]?.map (logical batch.decoded.children) := by
  obtain ⟨_, _, _, _, _, _, _, rows⟩ := w
  simp [rows.2.2]

/-- Separate physical child length and the number of materialized elements. -/
theorem BlockAt.cost {f : Field} (w : BlockAt ipc f input b batch) :
    batch.childCount = batch.decoded.children.length ∧
      visible batch.decoded.views = materialized batch.decoded.rows :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.cost w

/-- Sum both distinct charges across the original cuts. -/
theorem totals {f : Field}
    {bs : List FileBlock} {xs : List Batch} (w : List.Forall₂ (BlockAt ipc f input) bs xs) :
    children xs = (xs.map fun x => x.decoded.children.length).sum ∧
      copies xs = (xs.map fun x => materialized x.decoded.rows).sum :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.totals w

/-- Footer extents agree with the original record before payload decoding. -/
theorem block_eq {f : Field} {size : Nat} {l : Layout}
    (fr : FrameAt limits input b.offset size b.bodyLength l) (sz : 8 + size = b.metadataLength) :
    readBlock limits available f input p c b = readRecord limits available f input p c b.offset :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.block_eq fr sz

/-- Block acceptance on a well-formed carrier recovers its framing and exact payload. -/
theorem block_iff {f : Field} (wf : input.wf = true) :
    readBlock limits available f input p c b = .ok batch ↔
      BlockAt limits.ipc f input b batch ∧
      Within limits available (p + batch.decoded.rows.length) (c + batch.childCount) (visible batch.decoded.views) :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.block_iff wf

/-- Only an ordinal outside the validated index returns none. -/
theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits available input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.absent_iff w

/-- Under the full index, only the selected payload and its fresh limits matter. -/
theorem indexed_iff (w : IndexAt limits.ipc input ix)
    (pos : ix.blocks[i]? = some b) (batch : Batch) :
    readAt limits available input i = .ok (some batch) ↔
      BlockAt limits.ipc ix.field input b batch ∧
        Within limits available batch.decoded.rows.length batch.childCount (visible batch.decoded.views) :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.indexed_iff w pos batch

/-- Ordered traversal checks every block and the three independent cumulative bounds. -/
theorem whole_iff (w : IndexAt limits.ipc input ix) (out : Observed) :
    read limits available input = .ok out ↔ out.field = ix.field ∧
      List.Forall₂ (BlockAt limits.ipc ix.field input) ix.blocks out.batches ∧
      Within limits available (parents out.batches) (children out.batches) (copies out.batches) :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.whole_iff w out

/-- Every indexed read of an admitted file recovers its original batch or absence. -/
theorem read_indexed (w : IndexAt limits.ipc input ix) {out : Observed}
    (h : read limits available input = .ok out) :
    readAt limits available input i = .ok out.batches[i]? :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.read_indexed w h

/-- After the admitted prefix, excessive rows or physical slots fail from the
next frame alone. Parent overflow takes precedence. -/
theorem count_limit (w : IndexAt limits.ipc input ix)
    {front rest : List FileBlock} {xs : List Batch} {b : FileBlock}
    (cut : ix.blocks = front ++ b :: rest)
    (wire : List.Forall₂ (BlockAt limits.ipc ix.field input) front xs)
    (cap : Within limits available (parents xs) (children xs) (copies xs))
    {size : Nat} {l : Layout} (fr : FrameAt limits input b.offset size b.bodyLength l)
    (sz : 8 + size = b.metadataLength)
    (short : ¬ Budget limits (parents xs + l.parent.length) (children xs + l.child.length)) :
    read limits available input =
      .error (.record front.length (if limits.totalRows < parents xs + l.parent.length then .rowLimit else .childLimit)) :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.count_limit w cut wire cap fr sz short

/-- After the admitted prefix, parent and physical limits must still fit.
The failing frame needs descriptor fit, parent bitmap, null count and
valid signed LE64 ranges at every parent, including nulls. No child column or suffix payload witness is needed. -/
theorem visible_limit (w : IndexAt limits.ipc input ix)
    {front rest : List FileBlock} {xs : List Batch} {b : FileBlock}
    (cut : ix.blocks = front ++ b :: rest)
    (wire : List.Forall₂ (BlockAt limits.ipc ix.field input) front xs)
    (cap : Within limits available (parents xs) (children xs) (copies xs))
    {size : Nat} {l : Layout} (fr : FrameAt limits input b.offset size b.bodyLength l)
    (sz : 8 + size = b.metadataLength)
    (counts : Budget limits (parents xs + l.parent.length) (children xs + l.child.length))
    {vs : List View} (ranges : ViewsAt l (input.slice (b.offset + b.metadataLength) b.bodyLength) vs)
    (short : available < copies xs + visible vs) :
    read limits available input = .error (.record front.length .childLimit) :=
  Proofs.Formats.Feather.V2.LargeListViewInt32.File.visible_limit w cut wire cap fr sz counts ranges short

end Silmaril.Formats.Feather.V2.LargeListViewInt32.File
