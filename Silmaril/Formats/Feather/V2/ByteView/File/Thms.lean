module

public import Silmaril.Formats.Feather.V2.ByteView.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.ByteView.File.Index
import Silmaril.Proofs.Formats.Feather.V2.ByteView.File.Block
import Silmaril.Proofs.Formats.Feather.V2.ByteView.File.Traversal

/-! Independent readback for the opt-in singleton BinaryView and Utf8View
file reader. The index includes both original schemas and terminal EOS.
Converse payload laws assume independent framing of the visited blocks. -/

public section

namespace Silmaril.Formats.Feather.V2.ByteView.File

open Arrow (Limits FileBlock)
open Arrow.BinaryView

variable {ipc : Limits} {limits : Column.Limits} {s input : KBytes} {ix : Index} {i : Nat}
  {f : Arrow.BinaryView.Schema.Field} {b : FileBlock} {rec : Record} {out : Observed}

/-- Recover the original ordered block vector and complete singleton footer field. -/
theorem read_footer (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix :=
  Proofs.Formats.Feather.V2.ByteView.File.read_footer w

/-- A gap or failed global extent check rejects every ordinal before payload access. -/
theorem coverage_error (limits : Column.Limits)
    (w : IndexPrefix ipc input ix) (before : 8 ≤ w.span.start)
    (gap : ¬ Arrow.FileReader.BlocksFit w.span.start (16 + w.schemaSize) ix.blocks) (i : Nat) :
    readAt ipc limits input i = .error (.ipc (.malformed .batchLayout)) ∧
      read ipc limits input = .error (.ipc (.malformed .batchLayout)) :=
  Proofs.Formats.Feather.V2.ByteView.File.coverage_error limits w before gap i

/-- Checked coverage and EOS leave only normalized field comparison, including at zero records. -/
theorem index_eq (w : IndexLayout ipc input ix f) :
    readIndex ipc input = if f ≠ ix.field then .error .schemaMismatch else .ok ix :=
  Proofs.Formats.Feather.V2.ByteView.File.index_eq w

/-- The original frame and slots suffice, without a successful parser or decoder premise. -/
theorem block_eq (h : BlockAt ipc limits input f b rec) :
    readBlock ipc limits input f b = .ok rec :=
  Proofs.Formats.Feather.V2.ByteView.File.block_eq h

/-- Invert payload admission only with independent framing at this block. -/
theorem block_iff (fr : Framed ipc limits.dataBuffers input f b) :
    readBlock ipc limits input f b = .ok rec ↔ BlockAt ipc limits input f b rec :=
  Proofs.Formats.Feather.V2.ByteView.File.block_iff fr

/-- Lowering row and logical output caps keeps the exact physical witness.
UTF-8 is charged by the length of the original bytes, with multiplicity. -/
theorem remaining_iff {rows out : Nat} (hr : rows ≤ limits.rows) (ho : out ≤ limits.outputBytes) :
    BlockAt ipc { limits with rows, outputBytes := out } input f b rec ↔
      BlockAt ipc limits input f b rec ∧ rec.node.length ≤ rows ∧ rec.output ≤ out :=
  Proofs.Formats.Feather.V2.ByteView.File.remaining_iff hr ho

/-- Retain the original count word, descriptor geometry and field-node counts. -/
theorem storage (h : BlockAt ipc limits input f b rec) :
    rec.block = b ∧ rec.field = f ∧
    counts rec.field.kind rec.values = (rec.node.length, rec.node.nullCount) ∧
    (input.slice (b.offset + 8) (b.metadataLength - 8)).readLE rec.countOffset 8 = some rec.data.length ∧
    Arrow.BuffersFit b.bodyLength 0 (rec.validity :: rec.views :: rec.data) :=
  Proofs.Formats.Feather.V2.ByteView.File.storage h

/-- A bad variadic count is local to this record. No body or later descriptor evidence is needed. -/
theorem count_refusal {size length rows total first n : Nat}
    (wf : input.wf = true) (env : Arrow.EnvelopeWire ipc input.toList b.offset (.metadata size))
    (extent : 8 + size = b.metadataLength)
    (w : VectorsAt ipc (input.slice (b.offset + 8) size) length rows total first)
    (word : (input.slice (b.offset + 8) size).readLE first 8 = some n)
    (bad : ¬ (n < 2^63 ∧ n ≤ limits.dataBuffers ∧ total = 2 + n)) :
    readBlock ipc limits input f b = .error (.metadata
      (if 2^63 ≤ n then .negativeCount else if limits.dataBuffers < n then .dataBufferLimit
        else .descriptorCount (2 + n) total)) :=
  Proofs.Formats.Feather.V2.ByteView.File.count_refusal wf env extent w word bad

/-- A missing ordinal is distinct from a present zero-row record. -/
theorem absent_iff (w : IndexAt ipc input ix) :
    readAt ipc limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.ByteView.File.absent_iff w

/-- Only the chosen block needs a frame for the converse. -/
theorem indexed_iff (w : IndexAt ipc input ix) (pos : ix.blocks[i]? = some b)
    (fr : Framed ipc limits.dataBuffers input ix.field b) :
    readAt ipc limits input i = .ok (some rec) ↔ BlockAt ipc limits input ix.field b rec :=
  Proofs.Formats.Feather.V2.ByteView.File.indexed_iff w pos fr

/-- Use fresh caps and visit only the selected payload after checking the whole index. -/
theorem indexed (w : IndexAt ipc input ix) (pos : ix.blocks[i]? = some b)
    (h : BlockAt ipc limits input ix.field b rec) : readAt ipc limits input i = .ok (some rec) :=
  Proofs.Formats.Feather.V2.ByteView.File.indexed w pos h

/-- With an independent index and frames, admission is exactly ordered per-record
readback under the full caps plus the two aggregate limits. -/
theorem whole_iff (w : IndexAt ipc input ix)
    (frames : ∀ b ∈ ix.blocks, Framed ipc limits.dataBuffers input ix.field b) :
    read ipc limits input = .ok out ↔ Ordered ipc limits input ix out :=
  Proofs.Formats.Feather.V2.ByteView.File.whole_iff w frames

/-- Independent block witnesses and the two cumulative bounds suffice. -/
theorem whole (w : IndexAt ipc input ix) (h : Ordered ipc limits input ix out) :
    read ipc limits input = .ok out :=
  Proofs.Formats.Feather.V2.ByteView.File.whole w h

/-- Once every block meets the fresh limits, the two cumulative bounds are
necessary and sufficient for any successful whole-file read. -/
theorem fits_iff (w : IndexAt ipc input ix) {xs : List Record}
    (wire : List.Forall₂ (BlockAt ipc limits input ix.field) ix.blocks xs) :
    (∃ result, read ipc limits input = .ok result) ↔ rows xs ≤ limits.rows ∧ output xs ≤ limits.outputBytes :=
  Proofs.Formats.Feather.V2.ByteView.File.fits_iff w wire

/-- Every ordinal agrees with a whole-file witness, including absence and empty cuts. -/
theorem read_indexed (w : IndexAt ipc input ix) (h : Ordered ipc limits input ix out) :
    readAt ipc limits input i = .ok out.batches[i]? :=
  Proofs.Formats.Feather.V2.ByteView.File.read_indexed w h

/-- Keep every original block, with its offset and both lengths, in footer order. -/
theorem cuts (h : Ordered ipc limits input ix out) :
    out.batches.map Record.block = ix.blocks :=
  Proofs.Formats.Feather.V2.ByteView.File.cuts h

/-- An independently admitted prefix followed by a local error at the remaining
allowance determines the first failing ordinal. No suffix payload is required. -/
theorem record_error (w : IndexAt ipc input ix)
    {front rest : List FileBlock} {xs : List Record} {err : Stream.BatchError}
    (cut : ix.blocks = front ++ b :: rest)
    (wire : List.Forall₂ (BlockAt ipc limits input ix.field) front xs)
    (cap : rows xs ≤ limits.rows ∧ output xs ≤ limits.outputBytes)
    (fail : readBlock ipc { limits with rows := limits.rows - rows xs, outputBytes := limits.outputBytes - output xs }
      input ix.field b = .error err) :
    read ipc limits input = .error (.record front.length err) :=
  Proofs.Formats.Feather.V2.ByteView.File.record_error w cut wire cap fail

end Silmaril.Formats.Feather.V2.ByteView.File
