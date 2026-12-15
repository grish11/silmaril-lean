module

public import Silmaril.Formats.Feather.V2.Recursive.Batch.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch.Metadata
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Defs

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch

open Silmaril.Formats
open Arrow (RecordBatch FieldNode Buffer)
open Arrow.RecursiveSchema (Wire.Kind Field Schema)
open Arrow.RecursiveSchema.Batch
open Feather.V2.Recursive.Batch
open Feather.V2.Temporal.Metadata (BatchAt)

private theorem cast_end {s : KBytes} {m n z : Nat} (e : m = n)
    (a : OffsetPrefix s m z) (b : OffsetPrefix s n z) :
    cast (congrArg (fun k => Except Error {v // OffsetPrefix s k v}) e) (.ok ⟨z, a⟩) =
      .ok ⟨z, b⟩ := by
  cases e
  rfl

private theorem scan {s : KBytes} {n i a z : Nat} (b : Nat) (steps : Steps s n i a z)
    (pre : OffsetPrefix s i a) :
    ∃ h, scanOffsets s b n i a pre = .ok ⟨z, h⟩ := by
  induction steps with
  | done => exact ⟨_, rfl⟩
  | @next n i a v z word sign order _ ih =>
    have off : Arrow.Body.offsetAt s (i + 1) = some v := by
      simp [Arrow.Body.offsetAt, word, sign]
    obtain ⟨pr, eq⟩ := ih (.step pre off order)
    have arith : n + (i + 1) = (n + 1) + i := by omega
    refine ⟨arith ▸ pr, ?_⟩
    unfold scanOffsets
    split
    · simp_all
    · rename_i value read
      have := Option.some.inj (read.symm.trans off)
      subst value
      simp [order, eq]
      exact cast_end arith _ _

private theorem offsets {s : KBytes} {n z : Nat} (b : Nat) (h : Offsets s n z) :
    ∃ pr, readOffsets s b n = .ok ⟨z, pr⟩ := by
  have zero : Arrow.Body.offsetAt s 0 = some 0 := by simp [Arrow.Body.offsetAt, h.1]
  unfold readOffsets
  split
  · simp_all
  · exact scan b h.2 (.zero zero)
  · simp_all

variable {ipc : Arrow.Limits} {s body : KBytes} {r : RecordBatch} {len cap : Nat}
  (w : BatchAt ipc s r len) {c e : Cursor}

private theorem node_read {n : FieldNode} {rows : Nat}
    (idx : r.nodes[c.nodeIndex]? = some n) (height : n.length = rows)
    (nulls : n.nullCount ≤ n.length) (fit : c.slots + n.length ≤ cap) :
    ∃ pr, readNode (carrier w body cap) c rows = .ok ⟨n, pr⟩ := by
  have wire : NodeWire (carrier w body cap) c rows n := ⟨node_eq w idx, height, nulls, fit⟩
  refine ⟨wire, ?_⟩
  have bound : c.nodeIndex < (carrier w body cap).header.nodeCount :=
    (List.getElem?_eq_some_iff.mp idx).choose
  subst rows
  simp [readNode, Nat.not_le.mpr bound, witness_ok wire.original, nulls, wire.slots_bound,
    Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem buffer_read {b : Buffer} (h : Region r body c b) :
    ∃ pr, readBuffer (carrier w body cap) c = .ok ⟨b, pr⟩ := by
  have wire : BufferWire (carrier w body cap) c b := ⟨buffer_eq w h.ordinal, h.fits⟩
  refine ⟨wire, ?_⟩
  have bound : c.bufferIndex < (carrier w body cap).header.bufferCount :=
    (List.getElem?_eq_some_iff.mp h.ordinal).choose
  simp [readBuffer, Nat.not_le.mpr bound, witness_ok wire.original, wire.region,
    Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem payload_read {n : FieldNode} {k : Wire.Kind} {b : Option Buffer} {rows : Nat}
    (h : Own r body c n.length k b rows e) :
    ∃ pr, readStandardPayload (carrier w body cap) c n (.wire k) = .ok ⟨b, rows, e, pr⟩ := by
  cases h with
  | struct => exact ⟨.struct, rfl⟩
  | values signed buf extent =>
    obtain ⟨wire, eq⟩ := buffer_read (cap := cap) w buf
    refine ⟨.values signed wire extent, ?_⟩
    rcases signed with rfl | rfl <;>
      simp [readStandardPayload, readStandardPayload.readValues, eq, extent, bind, Except.bind, pure, Except.pure]
  | @list b last buf extent words =>
    obtain ⟨wire, eq⟩ := buffer_read (cap := cap) w buf
    change Offsets (Arrow.Body.sliceBuffer (carrier w body cap).body b) n.length rows at words
    obtain ⟨pr, read⟩ := offsets c.bufferIndex words
    refine ⟨.offsets wire extent pr, ?_⟩
    simp [readStandardPayload, eq, payloadBytes, extent, read, bind, Except.bind, pure, Except.pure]

private theorem forest_read {d rows : Nat} {fs : List Field} {ls : List FieldLayout}
    (h : Forest r body cap d rows fs c ls e) :
    let a := carrier w body cap
    ∃ pr, readFields a d rows (readField a d rows) fs c = .ok ⟨ls, e, pr⟩ := by
  let a := carrier w body cap
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | @cons d rows name nullable k children siblings c n v p childRows start kids middle rest stop
      arity idx height nulls fit valid extent own _ _ child tail =>
    obtain ⟨node, rn⟩ := node_read (body := body) w idx height nulls fit
    obtain ⟨validity, rv⟩ := buffer_read (cap := cap) w valid
    obtain ⟨payload, rp⟩ := payload_read (cap := cap) (n := n) w own
    obtain ⟨cw, rc⟩ := child
    obtain ⟨tw, rt⟩ := tail
    have ok : LayoutKind.arity k children.length = true := arity
    change LayoutKind.read (carrier w body cap) _ n k = .ok ⟨p, childRows, start, payload⟩ at rp
    have first : FieldWire a (d + 1) rows (.node name nullable k children) c
        (.field n v p kids) middle := .field ok node validity extent payload cw
    refine ⟨.cons first tw, ?_⟩
    simp [readFields, readField, ok, rn, rv, extent, rp, rc, rt, bind, Except.bind, pure, Except.pure]

public theorem partition_eq {limits : Limits} {schema : Schema} {ls : List FieldLayout}
    (h : Complete r body limits schema ls e) :
    ∃ out, partition (carrier w body limits.slots) limits.schema.depth schema = .ok out ∧
      out.fields.layouts = ls ∧ out.fields.next = e := by
  obtain ⟨wire, read⟩ := forest_read w h.forest
  let a := carrier w body limits.slots
  have ns : e.nodeIndex = a.header.nodeCount := h.nodes
  have bs : e.bufferIndex = a.header.bufferCount := h.buffers
  refine ⟨⟨⟨ls, e, wire⟩, ns, bs⟩, ?_, rfl, rfl⟩
  change partition a limits.schema.depth schema = _
  change readFields a _ a.header.rowCount (readField a _ a.header.rowCount) _ _ = _ at read
  simp [partition, read, ns, bs, bind, Except.bind, pure, Except.pure]
  rfl

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch
