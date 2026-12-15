module

public import Silmaril.Prelude.StructLayout.Defs
public import Silmaril.Prelude.ABI.Filling.Thms
import Init.Data.ByteArray.Lemmas

/-! Concatenation and slicing are inverse on the ABI's checked partition. -/

namespace Silmaril.Proofs.Prelude.StructLayout

open OffsetSet

variable {α : Type} (span : α → Span) (chunk : α → ByteArray)

private theorem join (xs : List α) (pre : ByteArray) (hi : Nat)
    (hc : contiguous (xs.map span) pre.size hi = true)
    (hf : ∀ x ∈ xs, (span x).Fits hi)
    (hw : ∀ x ∈ xs, (chunk x).size = (span x).length) :
    let b := pre ++ Blob.concatBytes (xs.map chunk)
    b.size = hi ∧ ∀ x ∈ xs, Blob.segment? (span x) b = some (chunk x) := by
  induction xs generalizing pre with
  | nil => simpa [contiguous, Blob.concatBytes] using hc
  | cons x xs ih =>
    have w := hw x (by simp)
    have fit := hf x (by simp)
    simp only [List.map_cons, contiguous] at hc
    have next : contiguous (xs.map span) (pre ++ chunk x).size hi = true := by
      rw [ByteArray.size_append, w]
      split at hc
      · simpa [‹(span x).length = 0›] using hc
      · obtain ⟨eq, rest⟩ := Bool.and_eq_true_iff.mp hc
        simpa [Span.stop, beq_iff_eq.mp eq] using rest
    obtain ⟨len, tail⟩ := ih (pre ++ chunk x) next
      (fun y h => hf y (.tail _ h)) (fun y h => hw y (.tail _ h))
    change (pre ++ (chunk x ++ Blob.concatBytes (xs.map chunk))).size = hi ∧ _
    rw [ByteArray.append_assoc] at len tail
    refine ⟨len, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with eq | hy
    · subst y
      change Blob.segment? (span x) (pre ++ (chunk x ++ Blob.concatBytes (xs.map chunk))) = _
      rw [Blob.segment?, len, ite_eq_left fit]
      split at hc
      · have emp : chunk x = ByteArray.empty := by
          rw [← ByteArray.extract_zero_size (b := chunk x), w, ‹(span x).length = 0›,
            ByteArray.extract_same]
        simp [Span.stop, ‹(span x).length = 0›, emp]
      · have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1
        rw [Span.stop, eq, ← w]
        have shift := ByteArray.extract_append_size_add (a := pre)
          (b := chunk x ++ Blob.concatBytes (xs.map chunk)) (i := 0) (j := (chunk x).size)
        rw [Nat.add_zero] at shift
        rw [shift, ByteArray.extract_append_eq_left rfl]
    · exact tail y hy

private theorem splitJoin (xs : List α) (b : ByteArray) (lo hi : Nat)
    (hc : contiguous (xs.map span) lo hi = true)
    (hf : ∀ x ∈ xs, (span x).Fits hi) :
    Blob.concatBytes (xs.map fun x => b.extract (span x).start (span x).stop) =
      b.extract lo hi := by
  induction xs generalizing lo with
  | nil =>
    have : lo = hi := beq_iff_eq.mp hc
    simp [this, Blob.concatBytes]
  | cons x xs ih =>
    have fit := hf x (by simp)
    have rest := fun y h => hf y (List.Mem.tail x h)
    simp only [List.map_cons, contiguous] at hc
    change b.extract (span x).start (span x).stop ++ Blob.concatBytes _ = _
    split at hc
    · rw [ih _ hc rest, Span.stop, ‹(span x).length = 0›, Nat.add_zero,
        ByteArray.extract_same, ByteArray.empty_append]
    · obtain ⟨eq, hc⟩ := Bool.and_eq_true_iff.mp hc
      rw [ih _ hc rest, ← beq_iff_eq.mp eq]
      exact (ByteArray.extract_eq_extract_append_extract _ (Nat.le_add_right _ _) fit).symm

variable (p : ABI.Plan α) (t : Bool)

private theorem checked :
    contiguous ((p.pieces t).map ABI.Piece.span) 0 (p.endOffset t) = true ∧
      ∀ e ∈ p.pieces t, e.span.Fits (p.endOffset t) := by
  have h := Placement.filled_check p.fields t
  change checkPartition (p.filled t) 0 (p.endOffset t) = true at h
  rw [← p.pieces_spans] at h
  simp only [checkPartition, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun e he => (h.2 _ (List.mem_map.mpr ⟨e, he, rfl⟩)).2⟩

public theorem assemble (f : ABI.Piece α → ByteArray)
    (hw : ∀ e ∈ p.pieces t, (f e).size = e.span.length) :
    let b := Blob.concatBytes ((p.pieces t).map f)
    b.size = p.endOffset t ∧ ∀ e ∈ p.pieces t, Blob.segment? e.span b = some (f e) := by
  simpa only [ByteArray.empty_append] using
    join ABI.Piece.span f (p.pieces t) ByteArray.empty _ (checked p t).1 (checked p t).2 hw

public theorem reconstruct (b : ByteArray) (h : b.size = p.endOffset t) :
    Blob.concatBytes ((p.pieces t).map fun e => b.extract e.span.start e.span.stop) = b := by
  rw [splitJoin ABI.Piece.span _ _ _ _ (checked p t).1 (checked p t).2, ← h,
    ByteArray.extract_zero_size]

end Silmaril.Proofs.Prelude.StructLayout
