module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Plan
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Record.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Int64 (Cell)
open Parquet.WholeFile.Ordered.V2Int64.Ipc
open Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
open Arrow.RecursiveSchema.Batch.Writer (encode encode_wire Encoded)
open Arrow.RecursiveSchema.Binary.Stream.Writer (serializeBatch)
open Arrow.Writer (packBuffers padding)

public theorem pieces_wf (cs : List Column) : ∀ b ∈ cs.flatMap Column.pieces, b.wf = true := by
  intro b h
  obtain ⟨c, _, h⟩ := List.mem_flatMap.mp h
  simp only [Column.pieces, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact Arrow.Writer.emitWords_wf _ _

private theorem buffer_bound (xs : List KBytes) (start : Nat) (b : Arrow.Buffer)
    (mem : b ∈ (packBuffers start xs).1) :
    b.offset + b.length ≤ start + (packBuffers start xs).2.len := by
  induction xs generalizing start with
  | nil => simp [packBuffers] at mem
  | cons x xs ih =>
    change b ∈ ⟨start, x.len⟩ :: (packBuffers (start + x.len + padding x.len) xs).1 at mem
    change _ ≤ start + (x.len + (padding x.len + (packBuffers _ xs).2.len))
    rcases List.mem_cons.mp mem with rfl | more
    · dsimp only; omega
    · have := ih _ more; omega

variable {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}
  {s : Parquet.WholeFile.Ordered.V2Int64.Schema} (g : Scan.Columns s Cell)

public theorem frame_record (slots : RequiredSlots g) (caps : RecordBounds ipc s.width g.rowCount) :
    let r := record g.rowCount (columns g)
    Arrow.StreamWriter.emitFrame ipc.schema.ipc r.message r.body = .ok (frame g) ∧
      (frame g).len = 8 + metadataSize s.width + s.width * extent g.rowCount := by
  let n := g.rowCount
  let cs := columns g
  let r := record n cs
  obtain ⟨p, _, exact, count, size⟩ := plan_record g slots caps
  have encoded := encode_wire g.rowCount p
  rw [exact] at encoded
  have count : r.metadata.buffers.length = 2 * s.width := encoded.bufferCount.trans count
  have length : r.body.len = s.width * extent n := encoded.bodyExtent.trans size
  have lengths : ∀ c ∈ cs, c.slots.length = n := by
    intro c h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact g.length_eq _
  have rows : r.metadata.rowCount = g.rowCount := rfl
  have ns : r.metadata.nodes = cs.map Column.node := rfl
  have aligned : r.body.len % 8 = 0 := Arrow.Writer.packBuffers_aligned _ _
  have wf : r.body.wf = true := Arrow.Writer.packBuffers_wf _ _ (pieces_wf cs)
  have signed : r.body.len < 2^63 := length.trans_lt caps.signedBody
  have body : r.body.len ≤ ipc.schema.ipc.bodyBytes := length.trans_le caps.body
  have ok : Arrow.StreamWriter.checkBody ipc.schema.ipc r.message r.body = .ok () := by
    simp [Arrow.StreamWriter.checkBody, Encoded.message, aligned, wf, Nat.not_lt.mpr body]
  have nodes : r.metadata.nodes.any (fun a => a.length ≥ 2^63 || a.nullCount ≥ 2^63) = false := by
    apply List.any_eq_false.mpr
    intro node h
    rw [ns] at h
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp h
    have small : c.node.length < 2^63 := (lengths c mem).trans_lt caps.signedRows
    have nulls : c.node.nullCount ≤ c.node.length := by
      unfold Column.node
      simpa [Column.bits] using List.countP_le_length (p := Option.isNone) (l := c.bits)
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have buffers : r.metadata.buffers.any (fun b => b.offset ≥ 2^63 || b.length ≥ 2^63) = false := by
    apply List.any_eq_false.mpr
    intro b mem
    have bound : b.offset + b.length ≤ 0 + r.body.len := buffer_bound _ 0 b mem
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have fields : r.metadata.nodes.length = s.width := by simp [ns, cs, columns]
  have maxBuffers : r.metadata.buffers.length ≤ 3 * ipc.schema.ipc.fields := by
    have := caps.fields
    omega
  have domain : Arrow.MetadataWriter.checkDomain ipc.schema.ipc r.message = .ok () := by
    simp only [Arrow.MetadataWriter.checkDomain, Encoded.message, rows, fields, Nat.not_le.mpr signed,
      Nat.not_le.mpr caps.signedRows, Nat.not_lt.mpr caps.rowsCap, Nat.not_lt.mpr caps.fields,
      Nat.not_lt.mpr maxBuffers, nodes, buffers, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      pure, Except.pure]
  have size : Arrow.MetadataWriter.wireSize r.message = metadataSize s.width := by
    change Arrow.MetadataWriter.Wire.batchSize _ _ = _
    rw [fields, count]; rfl
  have serialized : Arrow.MetadataWriter.serialize ipc.schema.ipc r.message = .ok (Arrow.MetadataWriter.encode r.message) := by
    simp only [Arrow.MetadataWriter.serialize, domain, size, Nat.not_lt.mpr caps.metadata,
      Nat.not_le.mpr caps.signedMetadata, ↓reduceIte]
  have emitted := Arrow.MetadataWriter.emit_of_serialize_of_readback serialized
    (Arrow.MetadataWriter.readMessage_record_of_serialize serialized)
  have accepted : Arrow.StreamWriter.emitFrame ipc.schema.ipc r.message r.body = .ok (frame g) := by
    simp only [Arrow.StreamWriter.emitFrame, ok, emitted, bind, Except.bind, pure, Except.pure]
    rfl
  refine ⟨accepted, ?_⟩
  rw [(Arrow.StreamWriter.emitFrame_exact accepted).2.1, size, show r.message.bodyLength = s.width * extent g.rowCount from length]

public theorem serialize_record (slots : RequiredSlots g) (caps : RecordBounds ipc s.width g.rowCount) :
    serializeBatch ipc (schema s) (batch g) = .ok (frame g) := by
  obtain ⟨p, plan, exact, _⟩ := plan_record g slots caps
  have accepted := (frame_record g slots caps).1
  simp only [serializeBatch, Arrow.RecursiveSchema.Batch.Writer.serializeWith, plan, bind, Except.bind,
    show (batch g).rowCount = g.rowCount from rfl, exact, accepted, Except.mapError]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
