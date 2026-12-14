module

public import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Payload
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2Plain.Binary (field)
open Parquet.WholeFile.Ordered.V2Plain.Binary.Writer (Column)
open Arrow.RecursiveSchema Arrow.RecursiveSchema.Batch
open Arrow.RecursiveSchema.Binary.Batch.Layout (Payload)
open Arrow.Writer (emitBitmap emitWords PackedWire)

public inductive LayoutOf (body : KBytes) : Column → FieldLayout Payload → Prop
  | signed {name layout} {xs : List (Option Int32)} {v w : Arrow.Buffer}
      (mask : Region body v (emitBitmap (xs.map (Option.map fun _ => ()))))
      (words : Region body w (emitWords 4 (xs.map fun x => (x.getD 0).toUInt32.toNat))) :
      LayoutOf body ⟨(name, .int32 layout), xs⟩
        (.field (Column.node ⟨(name, .int32 layout), xs⟩) v (.standard (some w)) [])
  | binary {name layout} {xs : List (Option Bytes)} {v o b : Arrow.Buffer}
      (mask : Region body v (emitBitmap (xs.map (Option.map fun _ => ()))))
      (offsets : Region body o (emitWords 4 (Writer.listOffsets ((Column.windows xs).map List.length))))
      (data : Region body b (emitWords 1 ((Column.windows xs).flatten.map UInt8.toNat))) :
      LayoutOf body ⟨(name, .byteArray layout), xs⟩
        (.field (Column.node ⟨(name, .byteArray layout), xs⟩) v (.binary o b) [])

private inductive Available (a : Carrier) : Nat → Nat → List KBytes → Prop
  | endAt {i prev} (eq : i = a.header.bufferCount) : Available a i prev []
  | more {i prev b piece rest} (lt : i < a.header.bufferCount)
      (atBuffer : Wire.batchBuffer a.metadata a.header i = .ok b)
      (fits : b.Fits a.body.len prev) (region : Region a.body b piece)
      (tail : Available a (i + 1) (b.offset + b.length) rest) : Available a i prev (piece :: rest)

variable {a : Carrier} {pieces : List KBytes} {k : Cursor}

private theorem available (wf : a.body.wf = true) {i prev start : Nat} {bs : List Arrow.Buffer}
    (count : i + bs.length = a.header.bufferCount)
    (atBuffer : ∀ j (h : j < bs.length), Wire.batchBuffer a.metadata a.header (i + j) = .ok bs[j])
    (ordered : Arrow.BuffersFit a.body.len prev bs) (packed : PackedWire a.body.toList start pieces bs) :
    Available a i prev pieces := by
  induction bs generalizing i prev start pieces with
  | nil =>
    cases pieces with
    | cons => contradiction
    | nil => exact .endAt (by simpa using count)
  | cons b bs ih =>
    cases pieces with
    | nil => contradiction
    | cons piece pieces =>
      have head := atBuffer 0 (by simp)
      have more := ih (i := i+1) (by simp at count; omega)
        (fun j h => by rw [show i + 1 + j = i + (j + 1) by omega]; exact atBuffer (j + 1) (by simpa using h))
        ordered.2 packed.2.2
      refine .more (by simp at count; omega) head ordered.1 ?_ more
      obtain ⟨rfl, bytes, _⟩ := packed
      exact ⟨rfl, KBytes.wf_slice _ _ _ wf ordered.1.2.2,
        (KBytes.toList_slice _ _ _ wf ordered.1.2.2).trans bytes⟩

private theorem buffer {piece : KBytes} (ready : Available a k.bufferIndex k.previousEnd (piece :: pieces)) :
    ∃ b, readBuffer a k = .ok b ∧ Region a.body b.val piece ∧
      Available a (k.afterBuffer b.val).bufferIndex (k.afterBuffer b.val).previousEnd pieces := by
  cases ready with
  | more lt read fits region rest =>
    simp only [readBuffer, Nat.not_le.mpr lt, witness_ok read, Except.mapError, bind, Except.bind,
      fits, ↓reduceIte, ↓reduceDIte, pure, Except.pure]
    exact ⟨_, rfl, region, rest⟩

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
  change Available _ pos.bufferIndex pos.previousEnd (c.payloads ++ pieces) at more
  obtain ⟨⟨name, ty⟩, xs⟩ := c
  cases ty with
  | int32 layout =>
    let c : Column := ⟨(name, .int32 layout), xs⟩
    obtain ⟨⟨w, _⟩, word, reg, rest⟩ := buffer (k := pos) more
    have size : w.length = payloadBytes .int32 c.node.length := by
      simpa [payloadBytes, c, Column.node, Arrow.Writer.emitWords_length] using reg.width
    have arity : LayoutKind.arity (Binary.Kind.wire .int32) 0 = true := rfl
    have load : ∃ r, LayoutKind.read a pos c.node (Binary.Kind.wire .int32) = .ok r ∧
        r.payload = Payload.standard (some w) ∧ r.next = pos.afterBuffer w := by
      change ∃ r, Binary.Batch.Layout.readPayload a pos c.node (.wire .int32) = .ok r ∧ _
      simp only [Binary.Batch.Layout.readPayload, Binary.Batch.Layout.readPayload.readStandard,
        readStandardPayload, readStandardPayload.readValues, word, size, ↓reduceDIte, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨⟨_, _, _, _⟩, ok, rfl, rfl⟩ := load
    dsimp only [pos, c] at ok
    simp only [field, readField, List.length_nil, arity, node, valid, extent, ok, readFields, ↓reduceDIte,
      bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, .signed mask reg, rfl, congrArg (k.slots + ·) length, rest⟩
  | byteArray layout =>
    change List (Option Bytes) at xs
    let c : Column := ⟨(name, .byteArray layout), xs⟩
    obtain ⟨⟨o, _⟩, offset, off, data⟩ := buffer (k := pos) more
    obtain ⟨⟨b, _⟩, payload, bytes, rest⟩ := buffer (k := pos.afterBuffer o) data
    have size : Binary.Batch.Layout.OffsetExtent c.node o b := by
      left
      simpa [c, Column.node, Parquet.WholeFile.Value, Column.windows, Writer.listOffsets, Arrow.Writer.emitWords_length] using off.width.ge
    have arity : LayoutKind.arity Binary.Kind.binary 0 = true := rfl
    have load : ∃ r, LayoutKind.read a pos c.node Binary.Kind.binary = .ok r ∧
        r.payload = Payload.binary o b ∧ r.next = (pos.afterBuffer o).afterBuffer b := by
      change ∃ r, Binary.Batch.Layout.readPayload a pos c.node .binary = .ok r ∧ _
      simp only [Binary.Batch.Layout.readPayload, offset, payload, size, ↓reduceDIte, bind, Except.bind,
        pure, Except.pure]
      exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨⟨_, _, _, _⟩, ok, rfl, rfl⟩ := load
    dsimp only [pos, c] at ok
    simp only [field, readField, List.length_nil, arity, node, valid, extent, ok, readFields, ↓reduceDIte,
      bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, .binary mask off bytes, rfl, congrArg (k.slots + ·) length, rest⟩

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

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback
