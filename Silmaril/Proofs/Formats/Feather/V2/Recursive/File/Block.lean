module

public import Silmaril.Formats.Feather.V2.Recursive.File.Defs
public import Silmaril.Formats.Feather.V2.Recursive.Position.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Index
import Silmaril.Formats.Feather.V2.Recursive.Position.Thms
import Silmaril.Formats.Feather.V2.Recursive.Batch.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import all Silmaril.Formats.Arrow.Metadata.Defs

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.File

open Silmaril.Formats
open Arrow.RecursiveSchema.Batch
open Feather.V2.Recursive.Position
open Feather.V2.Recursive.File

variable {limits : Limits} {input : KBytes} {schema : Arrow.RecursiveSchema.Schema}
  {blocks : List Arrow.FileBlock} {b : Arrow.FileBlock} {i : Nat}

public theorem missing (ix : IndexAt limits.schema input schema blocks) (pos : blocks[i]? = none) :
    readAt limits input i = .ok none := by
  simp [readAt, index_eq ix, pos, bind, Except.bind, pure, Except.pure]

public theorem lookup (ix : IndexAt limits.schema input schema blocks) (pos : blocks[i]? = some b) :
    readAt limits input i = (readBlock limits schema input b).map (fun x => some (schema, x)) := by
  simp only [readAt, index_eq ix, pos, bind, Except.bind, pure, Except.pure]
  cases readBlock limits schema input b <;> rfl

public theorem extent_error {size len : Nat} {r : Arrow.RecordBatch}
    (a : Feather.V2.Recursive.Batch.FrameAt limits.schema.ipc input b.offset size r len)
    (bad : 8 + size ≠ b.metadataLength ∨ len ≠ b.bodyLength) :
    readBlock limits schema input b =
      .error (.ipc (.malformed (if 8 + size ≠ b.metadataLength then .metadataLength else .bodyLength))) := by
  have env := (Arrow.readEnvelope_iff _ _ _ _ a.source).mpr a.envelope
  have hdr := Feather.V2.Recursive.Batch.header_eq a.metadata a.descriptors
  by_cases md : 8 + size = b.metadataLength
  · have body : len ≠ b.bodyLength := bad.resolve_left (not_not.mpr md)
    simp [readBlock, env, md, Arrow.RecursiveSchema.Wire.batchHeader, hdr,
      Feather.V2.Recursive.Batch.header, body, Except.mapError, bind, Except.bind, throw]
    rfl
  · simp [readBlock, env, md, Except.mapError, bind, Except.bind, throw]
    rfl

public theorem block_iff (w : RecordAt limits schema input b.offset) (x : Selected) :
    readBlock limits schema input b = .ok x ↔
      Extents w ∧ x.next = b.endOffset ∧ x.slots = w.stop.slots ∧
      ∃ p, w.Physical p ∧ Rows.ProjectionWire p x.observation := by
  by_cases fit : Extents w
  · obtain ⟨f, read, hf, _, rows⟩ := decode_iff w
    have hdr : Arrow.RecursiveSchema.Wire.batchHeader limits.schema.ipc
        (input.slice (b.offset + 8) f.metadataSize) = .ok f.header := f.metadata
    have md : 8 + f.metadataSize = b.metadataLength := by rw [hf.1, fit.1]
    have len : f.header.bodyLength = b.bodyLength := (congrArg (·.bodyLength) hf.2.1).trans fit.2
    have next : f.next = b.endOffset := by
      rw [Frame.next, Frame.bodyStart, Nat.add_assoc b.offset, md, len]
      rfl
    have slots : f.layout.fields.next.slots = w.stop.slots := congrArg (·.slots) hf.2.2.2.2.1
    rw [← rows]
    cases x
    cases decoded : Rows.decode f <;>
      simp [readBlock, f.envelope, md, hdr, len, read, decoded, next, slots, fit,
        Except.mapError, bind, Except.bind, pure, Except.pure, eq_comm]
  · have bad : 8 + w.size ≠ b.metadataLength ∨ w.len ≠ b.bodyLength := by
      unfold Extents at fit
      omega
    simp [extent_error w.frame bad, fit]

public theorem indexed_iff (ix : IndexAt limits.schema input schema blocks) (pos : blocks[i]? = some b)
    (w : RecordAt limits schema input b.offset) (other : Arrow.RecursiveSchema.Schema) (x : Selected) :
    readAt limits input i = .ok (some (other, x)) ↔
      other = schema ∧ Extents w ∧ x.next = b.endOffset ∧ x.slots = w.stop.slots ∧
      ∃ p, w.Physical p ∧ Rows.ProjectionWire p x.observation := by
  rw [lookup ix pos, ← block_iff w x]
  cases readBlock limits schema input b <;> simp [Except.map, eq_comm]

public theorem exact_rows (ix : IndexAt limits.schema input schema blocks) (pos : blocks[i]? = some b)
    (w : RecordAt limits schema input b.offset) (fit : Extents w)
    {p : Semantics.Observation} {out : Rows.Observation}
    (h : w.Physical p) (slots : Rows.ProjectionWire p out) :
    readAt limits input i = .ok (some (schema, ⟨b.endOffset, w.stop.slots, out⟩)) ∧
      b.endOffset + 8 ≤ ix.span.start ∧ w.stop.slots = (w.record.nodes.map Arrow.FieldNode.length).sum ∧
      w.stop.slots ≤ limits.slots ∧ w.record.rowCount ≤ limits.schema.ipc.rows ∧
      out.rows.length = w.record.rowCount ∧ ∀ row ∈ out.rows, Rows.RowFits schema.fields row := by
  obtain ⟨_, _, _, cursor, inside, _, _, _, count, typed⟩ := selected w ix pos fit h slots
  obtain ⟨rows, sum, cap⟩ := charge w
  exact ⟨(indexed_iff ix pos w _ _).mpr ⟨rfl, fit, rfl, rfl, p, h, slots⟩,
    cursor ▸ inside, sum, cap, rows, count, typed⟩

end Silmaril.Proofs.Formats.Feather.V2.Recursive.File
