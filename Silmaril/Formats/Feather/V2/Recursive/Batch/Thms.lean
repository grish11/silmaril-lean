module

public import Silmaril.Formats.Feather.V2.Recursive.Batch.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch.Metadata
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch.Assignment
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch.Partition
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch.Frame

/-! Original-byte structural readback for one signed recursive IPC V5 batch.
Positions follow the [flattened node and buffer order](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1313-L1392).
Native layout admission checks List offsets and storage extents. Bitmap
population, visible nullability and signed value decoding belong to the
subsequent semantic reader. -/

public section

namespace Silmaril.Formats.Feather.V2.Recursive.Batch

open Arrow (RecordBatch FieldNode Buffer BuffersFit)
open Arrow.RecursiveSchema (Wire.Kind Schema)
open Arrow.RecursiveSchema.Wire (batchHeaderFor batchNode batchBuffer)
open Arrow.RecursiveSchema.Batch

variable {ipc : Arrow.Limits} {s body input : KBytes} {r : RecordBatch} {len i off size : Nat}
  {limits : Limits} {schema : Schema} {layouts ls : List FieldLayout} {e stop : Cursor}

/-- Both signed vectors begin at the independently witnessed positions. -/
theorem header_eq (w : Temporal.Metadata.BatchAt ipc s r len) (cap : r.buffers.length ≤ 2 * ipc.fields) :
    batchHeaderFor 2 ipc s = .ok (header w) :=
  Proofs.Formats.Feather.V2.Recursive.Batch.header_eq w cap

/-- The native node at this ordinal exists exactly at the given vector slot. -/
theorem node_iff (w : Temporal.Metadata.BatchAt ipc s r len) {n : FieldNode} :
    batchNode s (header w) i = .ok n ↔ r.nodes[i]? = some n :=
  Proofs.Formats.Feather.V2.Recursive.Batch.node_iff w

/-- Descriptor lookup uses the original ordinal, including zero-length entries. -/
theorem buffer_iff (w : Temporal.Metadata.BatchAt ipc s r len) {b : Buffer} :
    batchBuffer s (header w) i = .ok b ↔ r.buffers[i]? = some b :=
  Proofs.Formats.Feather.V2.Recursive.Batch.buffer_iff w

/-- Flattening the layout in preorder gives both complete original vectors.
The slot charge includes every position of every node, even if hidden. -/
theorem exhaustion (h : Complete r body limits schema layouts e) :
    layouts.flatMap nodes = r.nodes ∧ buffers layouts = r.buffers ∧
    e.slots = (r.nodes.map FieldNode.length).sum ∧ e.slots ≤ limits.slots ∧
    BuffersFit body.len 0 r.buffers :=
  Proofs.Formats.Feather.V2.Recursive.Batch.exhaustion h

/-- All descriptor starts are aligned. Earlier regions end by the next start.
An empty region can share its offset with the following descriptor. -/
theorem regions (h : Complete r body limits schema layouts e) :
    (∀ b ∈ r.buffers, b.offset % 8 = 0 ∧ b.offset + b.length ≤ body.len) ∧
    r.buffers.Pairwise (fun a b => a.offset + a.length ≤ b.offset) :=
  Proofs.Formats.Feather.V2.Recursive.Batch.regions h

/-- The native partition returns the complete assignment and its final cursor. -/
theorem partition_eq (w : Temporal.Metadata.BatchAt ipc s r len)
    (h : Complete r body limits schema ls e) :
    ∃ out, partition (carrier w body limits.slots) limits.schema.depth schema = .ok out ∧
      out.fields.layouts = ls ∧ out.fields.next = e :=
  Proofs.Formats.Feather.V2.Recursive.Batch.partition_eq w h

/-- Read the exact padded metadata and body on the original carrier. -/
theorem frame_eq (w : FrameAt limits.schema.ipc input off size r len)
    (h : Complete r (bodySlice input off size len) limits schema ls stop) :
    ∃ f, readFrame limits schema input off = .ok f ∧ f.metadataSize = size ∧
      f.header = header w.metadata ∧ f.body = bodySlice input off size len ∧
      f.layout.fields.layouts = ls ∧ f.layout.fields.next = stop ∧ f.next = off + 8 + size + len :=
  Proofs.Formats.Feather.V2.Recursive.Batch.frame_eq w h

/-- The schema-only plan binds each ordered field occurrence to its original
node and descriptors and accounts for both vector lengths. -/
theorem placement (w : FrameAt limits.schema.ipc input off size r len)
    (h : Complete r (bodySlice input off size len) limits schema ls stop) :
    ∃ plan, Placement.ofSchema limits.schema.depth schema = .ok plan ∧
      plan.next.node = r.nodes.length ∧ plan.next.buffer = r.buffers.length ∧
      Placement.FieldsBinding (carrier w.metadata (bodySlice input off size len) limits.slots) plan.fields ls :=
  Proofs.Formats.Feather.V2.Recursive.Batch.placement w h

/-- Each occupied byte belongs to the stated absolute slice of the input. -/
theorem absolute (w : FrameAt limits.schema.ipc input off size r len)
    (h : Complete r (bodySlice input off size len) limits schema ls stop)
    {b : Buffer} (mem : b ∈ r.buffers) :
    let start := off + 8 + size
    start + b.offset + b.length ≤ start + len ∧
      (Arrow.Body.sliceBuffer (bodySlice input off size len) b).toList =
        (input.toList.drop (start + b.offset)).take b.length :=
  Proofs.Formats.Feather.V2.Recursive.Batch.absolute w h mem

/-- Compose with independent schema evidence at the start of the same input. -/
theorem first_eq {schemaSize depth used : Nat}
    (sch : Feather.V2.Recursive.Schema.FrameAt limits.schema.ipc input schemaSize schema depth used)
    (d : depth ≤ limits.schema.depth) (u : used ≤ limits.schema.ipc.fields)
    (ok : Feather.V2.Recursive.Schema.Arity schema.fields)
    (w : FrameAt limits.schema.ipc input (8 + schemaSize) size r len)
    (h : Complete r (bodySlice input (8 + schemaSize) size len) limits schema ls stop) :
    ∃ f, readFirst limits input = .ok f ∧ f.schema = schema ∧ f.offset = 8 + schemaSize ∧
      f.batch.header = header w.metadata ∧ f.batch.layout.fields.layouts = ls ∧
      f.batch.layout.fields.next = stop ∧ f.batch.next = 8 + schemaSize + 8 + size + len :=
  Proofs.Formats.Feather.V2.Recursive.Batch.first_eq sch d u ok w h

/-- Given independent framing and metadata, characterize all layouts and cursors. -/
theorem frame_iff (w : FrameAt limits.schema.ipc input off size r len) :
    (∃ f, readFrame limits schema input off = .ok f ∧ f.layout.fields.layouts = ls ∧
      f.layout.fields.next = stop) ↔ Complete r (bodySlice input off size len) limits schema ls stop :=
  Proofs.Formats.Feather.V2.Recursive.Batch.frame_iff w

/-- Excess physical slots or invalid ordered extents prevent structural readback. -/
theorem refused (w : FrameAt limits.schema.ipc input off size r len)
    (bad : limits.slots < (r.nodes.map Arrow.FieldNode.length).sum ∨
      ¬ Arrow.BuffersFit len 0 r.buffers) :
    ∃ cause, readFrame limits schema input off = .error cause :=
  Proofs.Formats.Feather.V2.Recursive.Batch.refused w bad

/-- Reject an invalid schema plan or missing or extra entries in either vector. -/
theorem plan_refused (w : FrameAt limits.schema.ipc input off size r len)
    (bad : (Placement.ofSchema limits.schema.depth schema).toOption.map
      (fun p => (p.next.node, p.next.buffer)) ≠ some (r.nodes.length, r.buffers.length)) :
    ∃ cause, readFrame limits schema input off = .error cause :=
  Proofs.Formats.Feather.V2.Recursive.Batch.plan_refused w bad

end Silmaril.Formats.Feather.V2.Recursive.Batch
