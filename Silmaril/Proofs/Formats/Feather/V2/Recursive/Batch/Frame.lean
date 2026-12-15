module

public import Silmaril.Formats.Feather.V2.Recursive.Batch.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch.Metadata
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch.Partition
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch.Assignment
import Silmaril.Formats.Feather.V2.Recursive.Schema.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Placement.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch

open Silmaril.Formats
open Arrow (RecordBatch Buffer)
open Arrow.RecursiveSchema (Wire.Kind Schema)
open Arrow.RecursiveSchema.Batch
open Feather.V2.Recursive.Batch

variable {input : KBytes} {limits : Limits} {schema : Schema}
  {off size len : Nat} {r : RecordBatch} {ls : List FieldLayout} {stop : Cursor}

public theorem frame_eq (w : FrameAt limits.schema.ipc input off size r len)
    (h : Complete r (bodySlice input off size len) limits schema ls stop) :
    ∃ f, readFrame limits schema input off = .ok f ∧ f.metadataSize = size ∧
      f.header = header w.metadata ∧ f.body = bodySlice input off size len ∧
      f.layout.fields.layouts = ls ∧ f.layout.fields.next = stop ∧ f.next = off + 8 + size + len := by
  have env := (Arrow.readEnvelope_iff _ _ _ _ w.source).mpr w.envelope
  have md : Arrow.RecursiveSchema.Wire.batchHeaderFor (LayoutKind.buffersPerField (K := Wire.Kind))
      limits.schema.ipc (input.slice (off + 8) size) = .ok (header w.metadata) :=
    header_eq w.metadata w.descriptors
  have body : Arrow.readBody limits.schema.ipc input (off + 8 + size) (header w.metadata).bodyLength =
      .ok (bodySlice input off size len) :=
    (Arrow.readBody_iff ..).mpr ⟨w.aligned, w.padded, w.budget, w.inside, rfl⟩
  obtain ⟨part, read, layouts, cursor⟩ := partition_eq w.metadata h
  refine ⟨⟨size, header w.metadata, _, part, w.source, env, md, body⟩,
    ?_, rfl, rfl, rfl, layouts, cursor, rfl⟩
  rw [readFrame_of_envelope w.source env]
  unfold carrier at read
  simp [readMetadataFrame, witness_ok md, witness_ok body, Except.mapError,
    bind, Except.bind, read, pure, Except.pure]

public theorem placement (w : FrameAt limits.schema.ipc input off size r len)
    (h : Complete r (bodySlice input off size len) limits schema ls stop) :
    ∃ plan, Placement.ofSchema limits.schema.depth schema = .ok plan ∧
      plan.next.node = r.nodes.length ∧ plan.next.buffer = r.buffers.length ∧
      Placement.FieldsBinding (carrier w.metadata (bodySlice input off size len) limits.slots) plan.fields ls := by
  obtain ⟨f, _, ms, hdr, body, layouts, _⟩ := frame_eq w h
  obtain ⟨p, eq, ns, bs, binds⟩ := Placement.frame_agrees f
  rw [hdr] at ns bs
  rw [layouts] at binds
  simp only [Frame.carrier, ms, hdr, body] at binds
  exact ⟨p, eq, ns, bs, binds⟩

public theorem absolute (w : FrameAt limits.schema.ipc input off size r len)
    (h : Complete r (bodySlice input off size len) limits schema ls stop)
    {b : Buffer} (mem : b ∈ r.buffers) :
    let start := off + 8 + size
    start + b.offset + b.length ≤ start + len ∧
      (Arrow.Body.sliceBuffer (bodySlice input off size len) b).toList =
        (input.toList.drop (start + b.offset)).take b.length := by
  obtain ⟨f, _, ms, hdr, body, _, _, endEq⟩ := frame_eq w h
  obtain ⟨i, idx, eq⟩ := List.getElem_of_mem mem
  have read := buffer_eq w.metadata ((List.getElem?_eq_getElem idx).trans (congrArg some eq))
  have wire : BufferWire f.carrier {bufferIndex := i} b := by
    simp only [Frame.carrier, ms, hdr, body]
    exact ⟨read, (exhaustion h).2.2.2.2.mem_fits mem⟩
  have region := f.region_exact wire
  rw [endEq, body, Frame.bodyStart, ms] at region
  exact ⟨region.1, region.2.2⟩

public theorem first_eq {schemaSize depth used : Nat}
    (sch : Feather.V2.Recursive.Schema.FrameAt limits.schema.ipc input schemaSize schema depth used)
    (d : depth ≤ limits.schema.depth) (u : used ≤ limits.schema.ipc.fields)
    (ok : Feather.V2.Recursive.Schema.Arity schema.fields)
    (w : FrameAt limits.schema.ipc input (8 + schemaSize) size r len)
    (h : Complete r (bodySlice input (8 + schemaSize) size len) limits schema ls stop) :
    ∃ f, readFirst limits input = .ok f ∧ f.schema = schema ∧ f.offset = 8 + schemaSize ∧
      f.batch.header = header w.metadata ∧ f.batch.layout.fields.layouts = ls ∧
      f.batch.layout.fields.next = stop ∧ f.batch.next = 8 + schemaSize + 8 + size + len := by
  have src : Arrow.RecursiveSchema.readFrameFor Wire.Kind limits.schema input = .ok (schema, 8 + schemaSize) :=
    (Feather.V2.Recursive.Schema.frame_iff sch _ _).mpr ⟨rfl, rfl, d, u, ok⟩
  obtain ⟨f, eq, _, hdr, _, layouts, cursor, next⟩ := frame_eq w h
  refine ⟨⟨schema, 8 + schemaSize, src, f⟩, ?_, rfl, rfl, hdr, layouts, cursor, next⟩
  simp [readFirst, readFirstFor, witness_ok src, eq, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem frame_iff (w : FrameAt limits.schema.ipc input off size r len) :
    (∃ f, readFrame limits schema input off = .ok f ∧ f.layout.fields.layouts = ls ∧
      f.layout.fields.next = stop) ↔ Complete r (bodySlice input off size len) limits schema ls stop := by
  constructor
  · rintro ⟨f, _, rfl, rfl⟩
    have env := (Arrow.readEnvelope_iff _ _ _ _ w.source).mpr w.envelope
    have ms := Arrow.Envelope.metadata.inj (Except.ok.inj (f.envelope.symm.trans env))
    have md := f.metadata
    rw [ms] at md
    have hdr := Except.ok.inj (md.symm.trans (header_eq w.metadata w.descriptors))
    have bound := (Arrow.readBody_iff ..).mp f.body_read
    have body : f.body = bodySlice input off size len := by
      simpa [ms, hdr, header, bodySlice] using bound.2.2.2.2
    have repr : f.carrier = carrier w.metadata (bodySlice input off size len) limits.slots := by
      simp [Frame.carrier, ms, hdr, body, carrier]
    have wire := f.wire
    have tree := wire.preorder
    rw [repr] at tree
    rw (occs := .pos [1]) [congrArg (·.rowCount) hdr] at tree
    exact ⟨from_fields w.metadata tree, wire.exact_nodes.trans (congrArg (·.nodeCount) hdr),
      wire.exact_buffers.trans (congrArg (·.bufferCount) hdr)⟩
  · intro h
    obtain ⟨f, ok, _, _, _, layouts, cursor, _⟩ := frame_eq w h
    exact ⟨f, ok, layouts, cursor⟩

public theorem refused (w : FrameAt limits.schema.ipc input off size r len)
    (bad : limits.slots < (r.nodes.map Arrow.FieldNode.length).sum ∨
      ¬ Arrow.BuffersFit len 0 r.buffers) :
    ∃ cause, readFrame limits schema input off = .error cause := by
  cases eq : readFrame limits schema input off with
  | error cause => exact ⟨cause, rfl⟩
  | ok f =>
    have complete := (frame_iff w).mp ⟨f, eq, rfl, rfl⟩
    obtain ⟨_, _, count, cap, fits⟩ := exhaustion complete
    rcases bad with slots | overlap
    · omega
    · exact (overlap (by simpa [bodySlice, KBytes.len_slice] using fits)).elim

public theorem plan_refused (w : FrameAt limits.schema.ipc input off size r len)
    (bad : (Placement.ofSchema limits.schema.depth schema).toOption.map
      (fun p => (p.next.node, p.next.buffer)) ≠ some (r.nodes.length, r.buffers.length)) :
    ∃ cause, readFrame limits schema input off = .error cause := by
  cases eq : readFrame limits schema input off with
  | error cause => exact ⟨cause, rfl⟩
  | ok f =>
    obtain ⟨p, plan, ns, bs, _⟩ := placement w ((frame_iff w).mp ⟨f, eq, rfl, rfl⟩)
    exact (bad (by simp [plan, Except.toOption, ns, bs])).elim

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch
