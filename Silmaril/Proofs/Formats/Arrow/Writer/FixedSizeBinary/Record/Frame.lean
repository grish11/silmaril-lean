module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Read
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Packing
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Record.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms

namespace Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record

open Silmaril.Formats Silmaril.Formats.Arrow.Writer
open Silmaril.Formats.Arrow hiding Column
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record
open Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema (Declaration)

variable {l : Limits} {cs : List Column} {ds : List Buffer} {body : KBytes} {n : Nat}

private theorem size_eq (count : ds.length = 2 * cs.length) (size : Nat) :
    MetadataWriter.wireSize (message n cs ds size) = metadataSize cs.length := by
  simp [MetadataWriter.wireSize, message, metadataSize, count]

public theorem frame_wire (wf : body.wf = true) (wire : BodyWire body.toList n 0 cs ds)
    (caps : Bounds l n cs.length body.len) :
    let part := frame n cs ds body
    StreamWriter.emitFrame l (message n cs ds body.len) body = .ok part ∧
      part.wf = true ∧ part.len = 8 + metadataSize cs.length + body.len ∧ part.len % 8 = 0 := by
  let m := message n cs ds body.len
  obtain ⟨_, aligned, count, shapes, bounds⟩ := geometry wire rfl
  rw [KBytes.length_toList _ wf] at aligned bounds
  have nodes : (cs.map Column.node).any (fun a => a.length ≥ 2^63 || a.nullCount ≥ 2^63) = false := by
    apply List.any_eq_false.mpr
    intro node mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    have small : c.slots.length < 2^63 := by rw [(shapes c hc).2.1]; exact caps.signedRows
    have nulls := List.countP_le_length (p := Option.isNone) (l := c.slots)
    change ¬ (decide (c.slots.length ≥ 2^63) || decide (c.slots.countP Option.isNone ≥ 2^63)) = true
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have buffers : ds.any (fun b => b.offset ≥ 2^63 || b.length ≥ 2^63) = false := by
    apply List.any_eq_false.mpr
    intro b mem
    have bound := (bounds b mem).2
    have signed := caps.signedBody
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have maxBuffers : ds.length ≤ 3 * l.fields := by have := caps.count; omega
  have domain : MetadataWriter.checkDomain l m = .ok () := by
    simp only [MetadataWriter.checkDomain, m, message, List.length_map, Nat.not_le.mpr caps.signedBody,
      Nat.not_le.mpr caps.signedRows, Nat.not_lt.mpr caps.rows, Nat.not_lt.mpr caps.count,
      Nat.not_lt.mpr maxBuffers, nodes, buffers, decide_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, pure, Except.pure]
  have size : MetadataWriter.wireSize m = metadataSize cs.length := size_eq count _
  have serialized : MetadataWriter.serialize l m = .ok (MetadataWriter.encode m) := by
    simp only [MetadataWriter.serialize, domain, size, Nat.not_lt.mpr caps.metadata,
      Nat.not_le.mpr caps.signedMetadata, ↓reduceIte]
  have emitted := MetadataWriter.emit_of_serialize_of_readback serialized
    (MetadataWriter.readMessage_record_of_serialize serialized)
  have checked : StreamWriter.checkBody l m body = .ok () := by
    simp [StreamWriter.checkBody, m, message, aligned, wf, Nat.not_lt.mpr caps.body]
  have framed : StreamWriter.emitFrame l m body = .ok (frame n cs ds body) :=
    StreamWriter.emitFrame_of_metadata checked emitted
  obtain ⟨valid, len, _⟩ := StreamWriter.emitFrame_exact framed
  have metadata := (MetadataWriter.wireSize_aligned m).2
  rw [size] at len metadata
  change _ = 8 + _ + body.len at len
  exact ⟨framed, valid, len, by omega⟩

public theorem read_frame_at (wf : body.wf = true) (wire : BodyWire body.toList n 0 cs ds)
    (caps : Bounds l n cs.length body.len) {input : KBytes} {start : Nat}
    (valid : input.wf = true) (aligned : start % 8 = 0)
    (window : StreamWriter.Window (frame n cs ds body) input start) :
    readRecord l (cs.map Column.field) input start =
      .ok ⟨n, cs, start + (frame n cs ds body).len⟩ := by
  obtain ⟨framed, _, _, _⟩ := frame_wire wf wire caps
  obtain ⟨ok, len, env, metadata, raw, read, same⟩ := StreamWriter.emitFrame_exact framed
  have prefixAt := window.readEnvelope_at aligned ok env
  have metaAt := (congrArg (readMessage l) (window.slice 8 _ (by omega))).trans metadata
  have bodyAt := window.readBody_at aligned read
  rw [← Nat.add_assoc] at bodyAt
  obtain ⟨_, _, _, inside, sliced⟩ := (readBody_iff _ _ _ _ _).mp bodyAt
  have rawWf : raw.wf = true := sliced ▸ KBytes.wf_slice _ _ _ valid inside
  have columns := read_columns rawWf (same.symm ▸ wire) rfl
  simp only [readRecord, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, prefixAt,
    bind, Except.bind, metaAt, len]
  simp only [message] at bodyAt ⊢
  simp only [bodyAt, columns, pure, Except.pure]
  simp only [Nat.add_assoc]

private theorem emit_record (shape : ∀ c ∈ cs, c.Shape n)
    (caps : Bounds l n cs.length (bodyExtent n cs)) :
    emitRecord l (cs.map Column.field) n cs = .ok (canonical n cs) := by
  obtain ⟨wf, size, wire, _⟩ := packed_record shape
  have framed := (frame_wire wf wire (size.symm ▸ caps)).1
  simp only [emitRecord, List.length_map, Nat.not_lt.mpr caps.count, Nat.not_lt.mpr caps.rows,
    Nat.not_le.mpr caps.signedRows, Nat.not_lt.mpr caps.metadata, Nat.not_le.mpr caps.signedMetadata,
    Nat.not_lt.mpr caps.body, Nat.not_le.mpr caps.signedBody, ↓reduceIte]
  rw [ite_eq_right (by simp only [ne_eq, not_true_eq_false, false_or, not_not]; exact shape)]
  exact framed

public theorem emit_record_iff {fs : List Declaration} {bytes : KBytes} :
    emitRecord l fs n cs = .ok bytes ↔ cs.map Column.field = fs ∧
      (∀ c ∈ cs, c.Shape n) ∧ Bounds l n cs.length (bodyExtent n cs) ∧ bytes = canonical n cs := by
  constructor
  · intro ok
    have gates := ok
    unfold emitRecord at gates
    repeat' (split at gates <;> try contradiction)
    rename_i fields rows signedRows metadata signedMetadata shape body signedBody
    have h := not_or.mp shape
    have same := Classical.byContradiction h.1
    subst fs
    simp only [List.length_map] at fields metadata signedMetadata
    have bounds : Bounds l n cs.length (bodyExtent n cs) :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    have fits := Classical.byContradiction h.2
    exact ⟨rfl, fits, bounds, Except.ok.inj (ok.symm.trans (emit_record fits bounds))⟩
  · rintro ⟨rfl, shape, caps, rfl⟩
    exact emit_record shape caps

public theorem canonical_extent (shape : ∀ c ∈ cs, c.Shape n)
    (caps : Bounds l n cs.length (bodyExtent n cs)) :
    (canonical n cs).wf = true ∧ (canonical n cs).len = 8 + metadataSize cs.length + bodyExtent n cs ∧
      (canonical n cs).len % 8 = 0 := by
  obtain ⟨wf, size, wire, _⟩ := packed_record shape
  have h := (frame_wire wf wire (size.symm ▸ caps)).2
  rw [size] at h
  exact h

open MetadataWriter.FixedSizeBinarySchema in
public theorem first_record {input : KBytes} (valid : input.wf = true)
    (schema : SchemaBounds l (cs.map Column.field))
    (head : StreamWriter.Window (header (cs.map Column.field)) input 0)
    (wf : body.wf = true) (wire : BodyWire body.toList n 0 cs ds)
    (caps : Bounds l n cs.length body.len)
    (atRecord : StreamWriter.Window (frame n cs ds body) input (8 + schemaSize (cs.map Column.field))) :
    ∃ b, bindSchema l input = .ok b ∧ b.fields = cs.map Column.field ∧
      b.next = 8 + schemaSize b.fields ∧
      readRecord l b.fields input b.next = .ok ⟨n, cs, b.next + (frame n cs ds body).len⟩ := by
  obtain ⟨b, bound, fs, off⟩ := bind_schema schema valid head
  refine ⟨b, bound, fs, by rw [fs, off], ?_⟩
  rw [fs, off]
  have aligned := (metadata_extent (cs.map Column.field)).2.2.2
  exact read_frame_at wf wire caps valid (by omega) atRecord

public theorem zero_record (shape : ∀ c ∈ cs, c.Shape 0) (caps : Bounds l 0 cs.length 0) :
    (pack cs).2.len = 0 ∧ (pack cs).1 = List.replicate (2 * cs.length) ⟨0, 0⟩ ∧
      cs.map Column.node = List.replicate cs.length ⟨0, 0⟩ ∧
      (canonical 0 cs).len = 8 + metadataSize cs.length ∧ canonical 0 cs ≠ StreamWriter.eos := by
  have zero : bodyExtent 0 cs = 0 := by
    simp [bodyExtent, bodySize, padding, List.map_const']
  obtain ⟨wf, size, wire, _⟩ := packed_record shape
  have len := (canonical_extent (l := l) shape (by rwa [zero])).2.1
  rw [zero, Nat.add_zero] at len
  obtain ⟨_, _, count, _, bounds⟩ := geometry wire rfl
  rw [KBytes.length_toList _ wf, size, zero] at bounds
  refine ⟨size.trans zero, ?_, ?_, len, ?_⟩
  · apply List.eq_replicate_iff.mpr
    refine ⟨count, ?_⟩
    intro d mem
    have := (bounds d mem).2
    cases d; simp_all
  · apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro d mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    simp [Column.node, List.length_eq_zero_iff.mp (shape c hc).2.1]
  · intro eq
    have : StreamWriter.eos.len = 8 := rfl
    rw [eq, this] at len
    unfold metadataSize MetadataWriter.Wire.batchSize at len
    omega

end Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record
