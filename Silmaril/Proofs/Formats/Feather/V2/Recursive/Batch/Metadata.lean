module

public import Silmaril.Formats.Feather.V2.Recursive.Batch.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch

open Silmaril.Formats.Arrow
open RecursiveSchema.Wire
open Silmaril.Formats.Feather.V2.Recursive.Batch
open Silmaril.Formats.Feather.V2.Temporal.Metadata (BatchAt)
open Temporal.Metadata

variable {ipc : Limits} {s : KBytes} {r : RecordBatch} {len i : Nat} (w : BatchAt ipc s r len)

public theorem header_eq (cap : r.buffers.length ≤ 2 * ipc.fields) :
    batchHeaderFor 2 ipc s = .ok (header w) := by
  have vectors : batchVectors ipc s (view w.msg.payload) =
      .ok ⟨r.rowCount, w.nodeStart, r.nodes.length, w.bufferStart, r.buffers.length⟩ := by
    simp [batchVectors, shape w.shape, number w.rows w.msg.layout.objectBounds.2, w.signed,
      Nat.not_lt.mpr w.budget, elements w.nodeVector, elements w.bufferVector, check,
      bind, Except.bind, pure, Except.pure]
  simp [batchHeaderFor, message_at w.msg (by decide), vectors, Nat.not_lt.mpr w.nodeLimit,
    Nat.not_lt.mpr cap, absent w.compression, empty w.variadic, bind, Except.bind, header, pure, Except.pure]

public theorem node_eq {n : FieldNode} (h : r.nodes[i]? = some n) :
    batchNode s (header w) i = .ok n := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have words := w.nodes.get (by simpa using bound) bound
  simp only [List.get_eq_getElem, List.getElem_range] at words
  simp [batchNode, header, bound, readNodeAt, long words.1, long words.2, bind, Except.bind,
    pure, Except.pure]

public theorem buffer_eq {b : Buffer} (h : r.buffers[i]? = some b) :
    batchBuffer s (header w) i = .ok b := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have words := w.buffers.get (by simpa using bound) bound
  simp only [List.get_eq_getElem, List.getElem_range] at words
  simp [batchBuffer, header, bound, readBufferAt, long words.1, long words.2, bind, Except.bind,
    pure, Except.pure]

public theorem node_iff {n : FieldNode} :
    batchNode s (header w) i = .ok n ↔ r.nodes[i]? = some n := by
  refine ⟨fun read => ?_, node_eq w⟩
  by_cases bound : i < r.nodes.length
  · have pos := List.getElem?_eq_getElem bound
    have same := Except.ok.inj ((node_eq w pos).symm.trans read)
    rw [pos, same]
  · simp [batchNode, header, bound] at read

public theorem buffer_iff {b : Buffer} :
    batchBuffer s (header w) i = .ok b ↔ r.buffers[i]? = some b := by
  refine ⟨fun read => ?_, buffer_eq w⟩
  by_cases bound : i < r.buffers.length
  · have pos := List.getElem?_eq_getElem bound
    have same := Except.ok.inj ((buffer_eq w pos).symm.trans read)
    rw [pos, same]
  · simp [batchBuffer, header, bound] at read

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Batch
