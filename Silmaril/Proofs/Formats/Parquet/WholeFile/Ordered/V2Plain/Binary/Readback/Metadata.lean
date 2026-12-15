module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback

open Silmaril.Formats Arrow Arrow.RecursiveSchema.Wire

public theorem mapM_exact {α β ε : Type} {xs : List α} {ys : List β} {f : α → Except ε β} :
    xs.mapM f = .ok ys ↔ List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pure, Except.pure]
  | cons x xs ih =>
    constructor
    · intro h
      rw [List.mapM_cons] at h
      cases head : f x <;> cases tail : xs.mapM f <;>
        simp [head, tail, bind, Except.bind, pure, Except.pure] at h
      subst ys
      exact .cons head (ih.mp tail)
    · intro h
      cases h with
      | cons first rest => simp [List.mapM_cons, first, ih.mpr rest, bind, Except.bind, pure, Except.pure]

public theorem range_exact {α ε : Type} {xs : List α} {f : Nat → Except ε α} {n : Nat} :
    (List.range n).mapM f = .ok xs ↔ n = xs.length ∧ ∀ i (hi : i < xs.length), f i = .ok xs[i] := by
  rw [mapM_exact, List.forall₂_iff_get]
  simp only [List.length_range, List.get_eq_getElem, List.getElem_range]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, fun i hi => h i hi hi⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, fun i _ hi => h i hi⟩

/-- Both Arrow readers use the same V5 preamble, vector extents and
uncompressed record checks. Recover the recursive reader's indexed
lookups from the flat reader's exact traversal of those vectors. -/
public theorem indexed_metadata {ipc : Limits} {m : KBytes} {r : RecordBatch} {n : Nat}
    (read : readMessage ipc m = .ok ⟨.recordBatch r, n⟩) :
    ∃ h, batchHeaderFor 3 ipc m = .ok h ∧ h.rowCount = r.rowCount ∧ h.bodyLength = n ∧
      h.nodeCount = r.nodes.length ∧ h.bufferCount = r.buffers.length ∧
      (∀ i (hi : i < r.nodes.length), batchNode m h i = .ok r.nodes[i]) ∧
      (∀ i (hi : i < r.buffers.length), batchBuffer m h i = .ok r.buffers[i]) := by
  unfold readMessage at read
  cases msg : messageParts ipc m with
  | error => simp [msg, bind, Except.bind] at read
  | ok val =>
    obtain ⟨tag, payload, body⟩ := val
    simp only [msg, bind, Except.bind] at read
    split at read
    · cases f : schema ipc m payload <;> simp [f, Functor.map, Except.map, pure, Except.pure] at read
    · cases data : batch ipc m payload with
      | error => simp [data, Functor.map, Except.map] at read
      | ok record =>
        simp only [data, Functor.map, Except.map, pure, Except.pure, Except.ok.injEq] at read
        cases read
        unfold batch at data
        cases vec : batchVectors ipc m payload with
        | error => simp [vec, bind, Except.bind] at data
        | ok v =>
          simp only [vec, bind, Except.bind] at data
          split at data
          · contradiction
          · rename_i bound
            cases compression : noTable m payload 3 .compression <;> simp only [compression] at data
            · contradiction
            cases variadic : emptyVector m payload 4 8 8 .variadicBuffers <;> simp only [variadic] at data
            · contradiction
            cases nodes : (List.range v.nodeCount).mapM (readNodeAt m v.nodeFirst) <;> simp only [nodes] at data
            · contradiction
            cases buffers : (List.range v.bufferCount).mapM (readBufferAt m v.bufferFirst) <;> simp only [buffers] at data
            · contradiction
            cases Except.ok.inj data
            obtain ⟨nc, ns⟩ := range_exact.mp nodes
            obtain ⟨bc, bs⟩ := range_exact.mp buffers
            simp only [batchHeaderFor, msg, vec, bound, compression, variadic, ne_eq, not_true_eq_false,
              ↓reduceIte, bind, Except.bind, pure, Except.pure]
            refine ⟨_, rfl, rfl, rfl, nc, bc, ?_, ?_⟩
            · intro i hi; simpa [batchNode, nc, hi] using ns i hi
            · intro i hi; simpa [batchBuffer, bc, hi] using bs i hi
    · contradiction

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback
