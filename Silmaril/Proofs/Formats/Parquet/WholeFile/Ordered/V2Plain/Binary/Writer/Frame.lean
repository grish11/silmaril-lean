module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Plan
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Record.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
open Arrow.RecursiveSchema.Batch.Writer (encode encode_wire Encoded)
open Arrow.RecursiveSchema.Binary.Stream.Writer (serializeBatch)
open Arrow.Writer (packBuffers padding)

public theorem pieces_wf (cs : List Column) : ∀ b ∈ cs.flatMap Column.pieces, b.wf = true := by
  intro b h
  obtain ⟨⟨⟨_, k⟩, xs⟩, _, h⟩ := List.mem_flatMap.mp h
  cases k <;> simp only [Column.pieces, Column.payloads, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl <;> exact Arrow.Writer.emitWords_wf _ _
  · rcases h with rfl | rfl | rfl <;> exact Arrow.Writer.emitWords_wf _ _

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

private theorem buffer_count (cs : List Column) : (cs.map Column.bufferCount).sum ≤ 3 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have : c.bufferCount ≤ 3 := by unfold Column.bufferCount; split <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

variable {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

private theorem checked_frame {n : Nat} {cs : List Column} (caps : RecordBounds ipc n cs)
    (lengths : ∀ c ∈ cs, c.slots.length = n)
    (count : (record n cs).metadata.buffers.length = (cs.map Column.bufferCount).sum)
    (length : (record n cs).body.len = (cs.map Column.extent).sum) :
    Arrow.StreamWriter.emitFrame ipc.schema.ipc (record n cs).message (record n cs).body = .ok (frame n cs) := by
  let r := record n cs
  have rows : r.metadata.rowCount = n := rfl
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
  have fields : r.metadata.nodes.length = cs.length := by simp [ns]
  have maxBuffers : r.metadata.buffers.length ≤ 3 * ipc.schema.ipc.fields :=
    (count.trans_le (buffer_count cs)).trans (Nat.mul_le_mul_left _ caps.fields)
  have domain : Arrow.MetadataWriter.checkDomain ipc.schema.ipc r.message = .ok () := by
    simp only [Arrow.MetadataWriter.checkDomain, Encoded.message, rows, fields, Nat.not_le.mpr signed,
      Nat.not_le.mpr caps.signedRows, Nat.not_lt.mpr caps.rowsCap, Nat.not_lt.mpr caps.fields,
      Nat.not_lt.mpr maxBuffers, nodes, buffers, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      pure, Except.pure]
  have size : Arrow.MetadataWriter.wireSize r.message = metadataSize cs := by
    change Arrow.MetadataWriter.Wire.batchSize _ _ = _
    rw [fields, count]; rfl
  have serialized : Arrow.MetadataWriter.serialize ipc.schema.ipc r.message = .ok (Arrow.MetadataWriter.encode r.message) := by
    simp only [Arrow.MetadataWriter.serialize, domain, size, Nat.not_lt.mpr caps.metadata,
      Nat.not_le.mpr caps.signedMetadata, ↓reduceIte]
  have emitted := Arrow.MetadataWriter.emit_of_serialize_of_readback serialized
    (Arrow.MetadataWriter.readMessage_record_of_serialize serialized)
  change Arrow.StreamWriter.emitFrame _ r.message r.body = _
  simp only [Arrow.StreamWriter.emitFrame, ok, emitted, bind, Except.bind, pure, Except.pure]
  rfl

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits) (q : Scan.Projection file.schema)
  (g : Scan.Columns file.schema WholeFile.Value)

public theorem frame_record (mem : g ∈ file.groups) (caps : RecordBounds ipc g.rowCount (columns q g)) :
    let cs := columns q g
    let r := record g.rowCount cs
    Arrow.StreamWriter.emitFrame ipc.schema.ipc r.message r.body = .ok (frame g.rowCount cs) ∧
      (frame g.rowCount cs).len = 8 + metadataSize cs + (cs.map Column.extent).sum := by
  obtain ⟨p, _, exact, count, size⟩ := plan_record file q g mem caps
  have wire := encode_wire g.rowCount p
  rw [exact] at wire
  have lengths : ∀ c ∈ columns q g, c.slots.length = g.rowCount := by
    intro c h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact g.length_eq _
  have accepted := checked_frame caps lengths (wire.bufferCount.trans count) (wire.bodyExtent.trans size)
  have bytes := (Arrow.StreamWriter.emitFrame_exact accepted).2.1
  have nodes : (record g.rowCount (columns q g)).metadata.nodes.length = (columns q g).length := List.length_map ..
  refine ⟨accepted, ?_⟩
  change _ = 8 + Arrow.MetadataWriter.Wire.batchSize _ _ + (record g.rowCount (columns q g)).body.len at bytes
  rw [nodes, wire.bufferCount.trans count, wire.bodyExtent.trans size] at bytes
  exact bytes

public theorem serialize_record (mem : g ∈ file.groups) (caps : RecordBounds ipc g.rowCount (columns q g)) :
    serializeBatch ipc (Binary.schema q) (Binary.batch q g) = .ok (frame g.rowCount (columns q g)) := by
  obtain ⟨p, plan, exact, _⟩ := plan_record file q g mem caps
  have accepted := (frame_record file q g mem caps).1
  simp only [serializeBatch, Arrow.RecursiveSchema.Batch.Writer.serializeWith, plan, bind, Except.bind,
    show (Binary.batch q g).rowCount = g.rowCount from rfl, exact, accepted, Except.mapError]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
