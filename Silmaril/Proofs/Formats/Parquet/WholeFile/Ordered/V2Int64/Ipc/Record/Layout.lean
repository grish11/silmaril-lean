module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Buffers.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Buffers.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2Int64.Ipc
open Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Buffers
open Arrow.RecursiveSchema Arrow.RecursiveSchema.Batch
open Arrow.RecursiveSchema.Binary.Batch.Layout (Payload)
open Arrow.Writer (emitBitmap emitWords PackedWire)

public inductive LayoutOf (body : KBytes) : Column → FieldLayout Payload → Prop
  | signed {name layout} {xs : List (Option Int64)} {v w : Arrow.Buffer}
      (mask : Region body v (emitBitmap (xs.map (Option.map fun _ => ()))))
      (words : Region body w (emitWords 8 (xs.map fun x => (x.getD 0).toUInt64.toNat))) :
      LayoutOf body ⟨(name, layout), xs⟩
        (.field (Column.node ⟨(name, layout), xs⟩) v (.standard (some w)) [])

variable {a : Carrier} {pieces : List KBytes} {k : Cursor}

private theorem validity (c : Column) {v : Arrow.Buffer} (mask : Region a.body v (emitBitmap c.bits)) :
    ValidityExtent c.node v := by
  have count : c.bits.countP Option.isNone ≤ c.slots.length := by
    simpa [Column.bits] using List.countP_le_length (l := c.bits) (p := Option.isNone)
  have size := mask.width
  simp only [Arrow.Writer.emitBitmap_length, Column.bits, List.length_map] at size
  unfold ValidityExtent Column.node
  dsimp only
  omega

private theorem one (d n : Nat) (c : Column)
    (atNode : Wire.batchNode a.metadata a.header k.nodeIndex = .ok c.node)
    (lt : k.nodeIndex < a.header.nodeCount) (len : c.slots.length = n) (cap : k.slots + n ≤ a.slotLimit)
    (ready : Available a k.bufferIndex k.previousEnd (c.pieces ++ pieces)) :
    ∃ r, readField a (d + 1) n (field c.declaration) k = .ok r ∧ LayoutOf a.body c r.layout ∧
      r.next.nodeIndex = k.nodeIndex + 1 ∧ r.next.slots = k.slots + n ∧
      Available a r.next.bufferIndex r.next.previousEnd pieces := by
  have length : c.node.length = n := len
  have count : c.node.nullCount ≤ c.node.length := by
    simpa [Column.node, Column.bits] using List.countP_le_length (l := c.bits) (p := Option.isNone)
  have node : readNode a k n = .ok ⟨c.node, atNode, length, count, length ▸ cap⟩ := by
    simp only [readNode, Nat.not_le.mpr lt, witness_ok atNode, Except.mapError, bind, Except.bind,
      count.trans_eq length, length, cap, ↓reduceIte, ↓reduceDIte, pure, Except.pure]
  obtain ⟨⟨v, _⟩, valid, mask, more⟩ := buffer (k := k.afterNode c.node) ready
  have extent := validity c mask
  let pos := (k.afterNode c.node).afterBuffer v
  obtain ⟨⟨name, layout⟩, xs⟩ := c
  let c : Column := ⟨(name, layout), xs⟩
  obtain ⟨⟨w, _⟩, word, reg, rest⟩ := buffer (k := pos) more
  have size : w.length = payloadBytes .int64 c.node.length := by
    simpa [payloadBytes, c, Column.node, Arrow.Writer.emitWords_length] using reg.width
  have arity : LayoutKind.arity (Binary.Kind.wire .int64) 0 = true := rfl
  have load : ∃ r, LayoutKind.read a pos c.node (Binary.Kind.wire .int64) = .ok r ∧
      r.payload = Payload.standard (some w) ∧ r.next = pos.afterBuffer w := by
    change ∃ r, Binary.Batch.Layout.readPayload a pos c.node (.wire .int64) = .ok r ∧ _
    simp only [Binary.Batch.Layout.readPayload, Binary.Batch.Layout.readPayload.readStandard,
      readStandardPayload, readStandardPayload.readValues, word, size, ↓reduceDIte, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨⟨_, _, _, _⟩, ok, rfl, rfl⟩ := load
  dsimp only [pos, c] at ok
  simp only [field, readField, List.length_nil, arity, node, valid, extent, ok, readFields, ↓reduceDIte,
    bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl, .signed mask reg, rfl, congrArg (k.slots + ·) length, rest⟩

private theorem traverse (depth n : Nat) (cs : List Column)
    (fuel : cs ≠ [] → depth > 0)
    (size : ∀ c ∈ cs, c.slots.length = n)
    (nodes : k.nodeIndex + cs.length = a.header.nodeCount)
    (atNode : ∀ j (h : j < cs.length), Wire.batchNode a.metadata a.header (k.nodeIndex + j) = .ok cs[j].node)
    (budget : k.slots + cs.length * n ≤ a.slotLimit)
    (ready : Available a k.bufferIndex k.previousEnd (cs.flatMap Column.pieces)) :
    ∃ r, readFields a depth n (readField a depth n) (cs.map fun c => field c.declaration) k = .ok r ∧
      List.Forall₂ (LayoutOf a.body) cs r.layouts ∧
      r.next.nodeIndex = a.header.nodeCount ∧ r.next.bufferIndex = a.header.bufferCount := by
  induction cs generalizing k with
  | nil =>
    cases ready with
    | endAt done => exact ⟨_, rfl, .nil, nodes, done⟩
  | cons c cs ih =>
    cases depth with
    | zero => simp at fuel
    | succ d =>
      rw [List.forall_mem_cons] at size
      simp only [List.length_cons, Nat.succ_mul] at nodes budget
      obtain ⟨x, first, wire, next, spent, rest⟩ := one d n c (atNode 0 (by simp))
        (by omega) size.1 (by omega) ready
      obtain ⟨tail, read, layouts, endNode, endBuffer⟩ := ih (k := x.next) (by simp) size.2 (by omega)
        (fun j h => by
          rw [show x.next.nodeIndex + j = k.nodeIndex + (j + 1) by omega]
          exact atNode (j + 1) (by simpa using h)) (by omega) rest
      rw [List.map_cons]
      simp only [readFields, first, read, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl, .cons wire layouts, endNode, endBuffer⟩

public theorem partition_complete (cs : List Column) (depth : Nat)
    (fuel : cs ≠ [] → depth > 0) (size : ∀ c ∈ cs, c.slots.length = a.header.rowCount)
    (budget : cs.length * a.header.rowCount ≤ a.slotLimit)
    (nodes : cs.length = a.header.nodeCount)
    (atNode : ∀ j (h : j < cs.length), Wire.batchNode a.metadata a.header j = .ok cs[j].node)
    (bs : List Arrow.Buffer) (count : bs.length = a.header.bufferCount)
    (atBuffer : ∀ j (h : j < bs.length), Wire.batchBuffer a.metadata a.header j = .ok bs[j])
    (wf : a.body.wf = true) (ordered : Arrow.BuffersFit a.body.len 0 bs)
    (packed : PackedWire a.body.toList 0 (cs.flatMap Column.pieces) bs) :
    ∃ r, partition a depth ⟨cs.map fun c => field c.declaration⟩ = .ok r ∧
      List.Forall₂ (LayoutOf a.body) cs r.fields.layouts := by
  have ready := available (i := 0) wf (by simpa using count) (by simpa using atBuffer) ordered packed
  obtain ⟨r, read, layouts, ns, bs⟩ := traverse (k := {}) depth _ cs fuel size
    (by simpa using nodes) (by simpa using atNode) (by simpa using budget) ready
  simp only [partition, read, bind, Except.bind, ns, bs, ↓reduceDIte, pure, Except.pure]
  exact ⟨_, rfl, layouts⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
