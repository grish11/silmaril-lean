module

public import Silmaril.Semantics.BrookesRA.Closure.Defs

public section

namespace Silmaril.Semantics.BrookesRA.Proofs

variable {L V : Type} {M N : Model} {P Q : Frame L V → Prop} {t : Frame L V}

/-- Lemma 7.6. Only the larger view needs to avoid the open interval. -/
theorem pull_le {a b : View L} {e : Message L V} (he : e.valid) (hab : a ≤ b)
    (avoid : b e.loc ≤ e.start ∨ e.time ≤ b e.loc) : pull e a ≤ pull e b := by
  classical
  intro l
  unfold pull
  split <;> split
  · by_cases h : l = e.loc <;> simp [h, hab l]
  · rename_i ha hb
    by_cases h : l = e.loc
    · subst l
      rw [Function.update_self]
      rcases avoid with earlier | later
      · exact (hb (le_antisymm earlier (ha ▸ hab e.loc))).elim
      · exact later
    · simpa [h] using hab l
  · rename_i ha hb
    by_cases h : l = e.loc
    · subst l
      rw [Function.update_self]
      exact (hab _).trans (hb.symm ▸ he.le)
    · simpa [h] using hab l
  · exact hab l

theorem close_valid (h : Close M P t) : Valid t := by
  cases h with
  | seed v _ => exact v
  | step _ _ v => exact v

theorem close_least (seed : ∀ s, Valid s → P s → Q s)
    (stable : ∀ s u, Q s → rewrite M s u → Valid u → Q u)
    (h : Close M P t) : Q t := by
  induction h with
  | seed v p => exact seed _ v p
  | step _ r v ih => exact stable _ _ ih r v

theorem close_mono (rules : ∀ s u : Frame L V, rewrite M s u → rewrite N s u)
    (seeds : ∀ s, P s → Q s) (h : Close M P t) : Close N Q t := by
  exact close_least (fun s v p => Close.seed v (seeds s p))
    (fun s u q r v => Close.step q (rules s u r) v) h

theorem close_idem : Close M (Close M P) t ↔ Close M P t := by
  exact ⟨close_least (fun _ _ p => p) (fun _ _ q r v => q.step r v),
    fun h => .seed (close_valid h) h⟩

theorem close_null : Close .null P t ↔ Valid t ∧ P t := by
  constructor
  · intro h
    cases h with
    | seed v p => exact ⟨v, p⟩
    | step _ r _ => exact r.elim
  · exact fun h => .seed h.1 h.2

theorem concrete_into_abstract (h : Close .concrete P t) : Close .abstract P t := by
  exact close_mono (M := .concrete) (fun _ _ r => Or.imp_right Or.inl r) (fun _ p => p) h

end Silmaril.Semantics.BrookesRA.Proofs
