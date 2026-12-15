module

public import Silmaril.Formats.Feather.V2.Recursive.File.Defs
public import Silmaril.Formats.Feather.V2.Recursive.Position.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Index
import Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Block

/-! Original-byte index and selected-record laws. The
[IPC file specification](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1516-L1553)
requires schema, metadata version and custom metadata agreement. This
profile admits only V5, little endianness, empty custom metadata and
features, and no dictionaries. It uses contiguous aligned blocks and
modern pre-footer EOS. The native schema reader allows unnamed Struct
children. These laws do not characterize general Arrow conformance. -/

public section

namespace Silmaril.Formats.Feather.V2.Recursive.File

open Position
open Arrow.RecursiveSchema (Schema)
open Arrow.RecursiveSchema.Writer (equalFields equalField)

variable {lim : Arrow.RecursiveSchema.Limits} {s input : KBytes} {schema : Schema} {blocks : List Arrow.FileBlock}

/-- At sufficient depth the comparison recognizes exactly the ordered
recursive declarations, even for absent, empty or repeated names. -/
theorem compare_iff {i d used : Nat} (w : Schema.FieldsAt s i schema.fields d used)
    (n : Nat) (bound : d ≤ n) (other : Schema) :
    equalFields (equalField n) other.fields schema.fields = true ↔ other = schema :=
  Proofs.Formats.Feather.V2.Recursive.File.compare_iff w n bound other

/-- Recover the signed block vector and bounded field tree from just
the original footer. This check alone cannot establish file coverage. -/
theorem footer_eq {d used : Nat} (w : FooterAt lim.ipc s schema d used blocks)
    (depth : d ≤ lim.depth) (count : used ≤ lim.ipc.fields) (arity : Schema.Arity schema.fields) :
    readFooter lim s = .ok ⟨schema, blocks⟩ :=
  Proofs.Formats.Feather.V2.Recursive.File.footer_eq w depth count arity

/-- Read exactly the independently witnessed global index. No record
payload is a premise. Position.ordinal and Position.absent apply to these blocks. -/
theorem index_eq (ix : IndexAt lim input schema blocks) :
    readIndex lim input = .ok ⟨schema, blocks⟩ :=
  Proofs.Formats.Feather.V2.Recursive.File.index_eq ix

open Arrow.RecursiveSchema.Batch

variable {limits : Limits} {b : Arrow.FileBlock} {i : Nat}

/-- A missing ordinal returns none after successful index validation. -/
theorem missing (ix : IndexAt limits.schema input schema blocks) (pos : blocks[i]? = none) :
    readAt limits input i = .ok none :=
  Proofs.Formats.Feather.V2.Recursive.File.missing ix pos

/-- After global validation, only this block determines the result,
including any failure. No earlier or later payload evidence is needed. -/
theorem lookup (ix : IndexAt limits.schema input schema blocks) (pos : blocks[i]? = some b) :
    readAt limits input i = (readBlock limits schema input b).map (fun x => some (schema, x)) :=
  Proofs.Formats.Feather.V2.Recursive.File.lookup ix pos

/-- Reject a wrong extent even when both lengths add to the correct
total. Only framing and metadata geometry are needed, without a layout
or semantic witness. The prefix-inclusive metadata length is checked first. -/
theorem extent_error {size len : Nat} {r : Arrow.RecordBatch}
    (a : Batch.FrameAt limits.schema.ipc input b.offset size r len)
    (bad : 8 + size ≠ b.metadataLength ∨ len ≠ b.bodyLength) :
    readBlock limits schema input b =
      .error (.ipc (.malformed (if 8 + size ≠ b.metadataLength then .metadataLength else .bodyLength))) :=
  Proofs.Formats.Feather.V2.Recursive.File.extent_error a bad

/-- For an independently framed and partitioned block, both extents,
physical columns and their positional projection characterize success. -/
theorem block_iff (w : RecordAt limits schema input b.offset) (x : Selected) :
    readBlock limits schema input b = .ok x ↔
      Extents w ∧ x.next = b.endOffset ∧ x.slots = w.stop.slots ∧
      ∃ p, w.Physical p ∧ Rows.ProjectionWire p x.observation :=
  Proofs.Formats.Feather.V2.Recursive.File.block_iff w x

/-- The converse also assumes original index and selected record structure. -/
theorem indexed_iff (ix : IndexAt limits.schema input schema blocks) (pos : blocks[i]? = some b)
    (w : RecordAt limits schema input b.offset) (other : Arrow.RecursiveSchema.Schema) (x : Selected) :
    readAt limits input i = .ok (some (other, x)) ↔
      other = schema ∧ Extents w ∧ x.next = b.endOffset ∧ x.slots = w.stop.slots ∧
      ∃ p, w.Physical p ∧ Rows.ProjectionWire p x.observation :=
  Proofs.Formats.Feather.V2.Recursive.File.indexed_iff ix pos w other x

/-- Recover the exact schema, end cursor, fresh charge and typed rows. All
FieldNode lengths count, including hidden descendants. No cumulative bound
or acceptance of other batches follows. -/
theorem exact_rows (ix : IndexAt limits.schema input schema blocks) (pos : blocks[i]? = some b)
    (w : RecordAt limits schema input b.offset) (fit : Extents w)
    {p : Semantics.Observation} {out : Rows.Observation}
    (h : w.Physical p) (slots : Rows.ProjectionWire p out) :
    readAt limits input i = .ok (some (schema, ⟨b.endOffset, w.stop.slots, out⟩)) ∧
      b.endOffset + 8 ≤ ix.span.start ∧ w.stop.slots = (w.record.nodes.map Arrow.FieldNode.length).sum ∧
      w.stop.slots ≤ limits.slots ∧ w.record.rowCount ≤ limits.schema.ipc.rows ∧
      out.rows.length = w.record.rowCount ∧ ∀ row ∈ out.rows, Rows.RowFits schema.fields row :=
  Proofs.Formats.Feather.V2.Recursive.File.exact_rows ix pos w fit h slots

end Silmaril.Formats.Feather.V2.Recursive.File
