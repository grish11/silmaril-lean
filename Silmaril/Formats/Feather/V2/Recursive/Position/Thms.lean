module

public import Silmaril.Formats.Feather.V2.Recursive.Position.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Position.Frame
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Position.Block

/-! Arbitrary-position readback for recursive signed IPC V5 records.
The file corollaries use the [modern writer offset](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/ipc/writer.cc#L1490-L1504)
and [prefix-inclusive metadata size](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/ipc/message.cc#L604-L627).
They establish selection from independent evidence, without implementing
a recursive index reader or whole-file traversal. -/

public section

namespace Silmaril.Formats.Feather.V2.Recursive.Position

open Arrow (FileBlock)
open Arrow.FileReader (readFooterSpan)
open Arrow.RecursiveSchema.Batch

variable {limits : Limits} {schema : Arrow.RecursiveSchema.Schema} {input : KBytes} {off : Nat}

/-- Recover the original frame at the given position without rereading a schema. -/
theorem frame_eq (w : RecordAt limits schema input off) :
    ∃ f, readFrame limits schema input off = .ok f ∧ w.Matches f :=
  Proofs.Formats.Feather.V2.Recursive.Position.frame_eq w

/-- Rows and the sum of all physical node lengths are bounded afresh.
The sum includes masked descendants. -/
theorem charge (w : RecordAt limits schema input off) :
    w.record.rowCount ≤ limits.schema.ipc.rows ∧
      w.stop.slots = (w.record.nodes.map Arrow.FieldNode.length).sum ∧ w.stop.slots ≤ limits.slots :=
  Proofs.Formats.Feather.V2.Recursive.Position.charge w

/-- Locate each descriptor, including empty ones, in the original carrier. -/
theorem region (w : RecordAt limits schema input off) {b : Arrow.Buffer} (mem : b ∈ w.record.buffers) :
    let start := off + 8 + w.size
    start + b.offset + b.length ≤ start + w.len ∧
      (Arrow.Body.sliceBuffer w.body b).toList = (input.toList.drop (start + b.offset)).take b.length :=
  Proofs.Formats.Feather.V2.Recursive.Position.region w mem

/-- With independent structure fixed, characterize both native decoders on
the same frame. Neither direction requires evidence about other records. -/
theorem decode_iff (w : RecordAt limits schema input off) :
    ∃ f, readFrame limits schema input off = .ok f ∧ w.Matches f ∧
      (∀ p, Semantics.decode f = .ok p ↔ w.Physical p) ∧
      (∀ out, Rows.decode f = .ok out ↔ ∃ p, w.Physical p ∧ Rows.ProjectionWire p out) :=
  Proofs.Formats.Feather.V2.Recursive.Position.decode_iff w

/-- Physical admission guarantees existence of logical rows. -/
theorem total (w : RecordAt limits schema input off) {p : Semantics.Observation} (h : w.Physical p) :
    ∃ out, Rows.ProjectionWire p out :=
  Proofs.Formats.Feather.V2.Recursive.Position.total w h

/-- Read the specified physical columns and typed positional rows. -/
theorem exact_rows (w : RecordAt limits schema input off) {p : Semantics.Observation} {out : Rows.Observation}
    (h : w.Physical p) (slots : Rows.ProjectionWire p out) :
    ∃ f, readFrame limits schema input off = .ok f ∧ w.Matches f ∧
      Semantics.decode f = .ok p ∧ Rows.decode f = .ok out ∧
      out.rows.length = w.record.rowCount ∧ ∀ row ∈ out.rows, Rows.RowFits schema.fields row :=
  Proofs.Formats.Feather.V2.Recursive.Position.exact_rows w h slots

variable {lim : Arrow.RecursiveSchema.Limits} {blocks : List FileBlock} {i : Nat} {b : FileBlock}

/-- The shared span and envelope readers and the recursive schema message
reader recover the independently bound framing. -/
theorem framing (ix : IndexAt lim input schema blocks) :
    readFooterSpan lim.ipc input = .ok ix.span ∧
      Arrow.readEnvelope lim.ipc input 8 = .ok (.metadata ix.size) ∧
      Arrow.RecursiveSchema.readMessage lim (input.slice 16 ix.size) = .ok schema ∧
      Arrow.readEnvelope lim.ipc input (ix.span.start - 8) = .ok .eos :=
  Proofs.Formats.Feather.V2.Recursive.Position.framing ix

/-- The duplicate schema has the same native ordered field tree. -/
theorem footer_fields (ix : IndexAt lim input schema blocks) :
    Arrow.RecursiveSchema.FieldsWire (input.slice ix.span.start ix.span.length) lim.depth
      ix.footer.fields.first schema.fields.length schema.fields ix.used :=
  Proofs.Formats.Feather.V2.Recursive.Position.footer_fields ix

/-- The declarative index bounds the record count and excludes overlap. -/
theorem ordered (ix : IndexAt lim input schema blocks) :
    blocks.length ≤ lim.ipc.batches ∧
      blocks.Pairwise (fun a b => a.endOffset ≤ b.offset) :=
  Proofs.Formats.Feather.V2.Recursive.Position.ordered ix

/-- EOS immediately after the schema means no records. A zero-row batch
still has its own block and prefix. -/
theorem absent (ix : IndexAt lim input schema blocks) :
    blocks = [] ↔ 16 + ix.size + 8 = ix.span.start :=
  Proofs.Formats.Feather.V2.Recursive.Position.absent ix

/-- Bind a selected ordinal to the original signed footer words and
its aligned extent, ending before the pre-footer EOS. -/
theorem ordinal (ix : IndexAt lim input schema blocks) (pos : blocks[i]? = some b) :
    Temporal.Metadata.BlockAt (input.slice ix.span.start ix.span.length)
      (ix.footer.first + 24 * i) b ∧
    16 + ix.size ≤ b.offset ∧ b.offset % 8 = 0 ∧ 8 ≤ b.metadataLength ∧
      b.metadataLength % 8 = 0 ∧ b.bodyLength % 8 = 0 ∧ b.endOffset + 8 ≤ ix.span.start :=
  Proofs.Formats.Feather.V2.Recursive.Position.ordinal ix pos

/-- Even a matching end position cannot replace the two individual checks. -/
theorem extents_iff (w : RecordAt limits schema input b.offset) :
    (∃ f, readFrame limits schema input b.offset = .ok f ∧
      8 + f.metadataSize = b.metadataLength ∧ f.header.bodyLength = b.bodyLength) ↔ Extents w :=
  Proofs.Formats.Feather.V2.Recursive.Position.extents_iff w

/-- Read one original block under fresh limits. The index is declarative.
No admission of the other payloads or cumulative limit check is implied. -/
theorem selected (w : RecordAt limits schema input b.offset) (index : IndexAt limits.schema input schema blocks)
    (pos : blocks[i]? = some b) (fit : Extents w)
    {p : Semantics.Observation} {out : Rows.Observation}
    (h : w.Physical p) (slots : Rows.ProjectionWire p out) :
    ∃ f, readFrame limits schema input b.offset = .ok f ∧ w.Matches f ∧
      f.next = b.endOffset ∧ f.next + 8 ≤ index.span.start ∧
      f.body.toList = (input.toList.drop (b.offset + b.metadataLength)).take b.bodyLength ∧
      Semantics.decode f = .ok p ∧ Rows.decode f = .ok out ∧
      out.rows.length = w.record.rowCount ∧ ∀ row ∈ out.rows, Rows.RowFits schema.fields row :=
  Proofs.Formats.Feather.V2.Recursive.Position.selected w index pos fit h slots

end Silmaril.Formats.Feather.V2.Recursive.Position
