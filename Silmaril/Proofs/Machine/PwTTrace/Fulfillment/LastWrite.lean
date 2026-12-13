module

public import Silmaril.Machine.PwTTrace.Thms
public import Silmaril.Semantics.PwT.Fulfillment.Thms

public section

namespace Silmaril.Proofs.Machine.PwTTrace

open Silmaril.Semantics.PwT

theorem last_write {P : Model} {rf : Fulfillment.RF} (h : Fulfillment.Complete P rf)
    {word : List Action} (f : Fin word.length ≃ Occurrence P.events)
    (labels : ∀ i, P.label (f i).val = word.get i)
    (order : ∀ i j, P.dep (f i).val (f j).val → i < j)
    (j : Fin word.length) (read : (word.get j).isRead = true) :
    ∃ i, rf (f i).val (f j).val ∧ i < j ∧ (word.get i).matchesRead (word.get j) = true ∧
      ∀ k, k < j → (word.get k).blocks (word.get j) = true → k ≤ i := by
  obtain ⟨d, dj⟩ := h.covers _ (f j).property (by rw [labels]; exact read)
  obtain ⟨i, hi⟩ := f.surjective ⟨d, (h.edges.support dj).1⟩
  have ij : rf (f i).val (f j).val := by rw [hi]; exact dj
  refine ⟨i, ij, order _ _ (h.edges.ordered ij), ?_, ?_⟩
  · rw [← labels, ← labels]; exact h.edges.matching ij
  · intro k kj block
    rw [← labels, ← labels] at block
    rcases h.edges.separated ij _ (f k).property block with (eq | ki) | (eq | jk)
    · exact le_of_eq (f.injective (Subtype.ext eq))
    · exact (order _ _ ki).le
    · exact (ne_of_lt kj (f.injective (Subtype.ext eq.symm))).elim
    · exact (not_lt_of_ge kj.le (order _ _ jk)).elim

end Silmaril.Proofs.Machine.PwTTrace
