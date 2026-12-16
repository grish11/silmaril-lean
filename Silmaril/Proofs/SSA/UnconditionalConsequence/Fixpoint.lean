module

public import Silmaril.SSA.UnconditionalConsequence.Quotient

/-! # Pure parameter change and one-step unfolding -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open Silmaril.SSA.UnconditionalConsequence Cost

universe u
variable {D E A B C : Type u}

variable (g : Cost (D × A) (B ⊕ A))

theorem reidx_iter (v : E → D) :
    reidx (fun p : E × A => (v p.1, p.2)) (iter g) =
      iter (reidx (fun p : E × A => (v p.1, p.2)) g) := by
  funext ⟨e,a⟩ b n
  apply propext
  change Run g (v e) a b n ↔ Run _ e a b n
  constructor <;> intro h <;> induction h with
  | done r => exact .done r
  | step r _ ih => exact .step r ih

theorem iter_fix :
    Hom.mk (iter g) =
      Hom.mk (Cost.bind g (Cost.case (Cost.pure Prod.snd) (reidx (fun p => (p.1.1, p.2)) (iter g)))) := by
  apply Hom.mk_eq.mpr
  constructor
  · refine ⟨1, ?_⟩
    rintro ⟨d,a⟩ b n h
    cases h with
    | done r => exact ⟨n, ⟨.inl b, n, 0, r, ⟨rfl, rfl⟩, rfl⟩, by simp⟩
    | step r s => exact ⟨_, ⟨.inr _, _, _, r, s, rfl⟩, by omega⟩
  · refine ⟨2, ?_⟩
    rintro ⟨d,a⟩ b _ ⟨(c | a'), i, j, r, s, rfl⟩
    · obtain ⟨rfl, rfl⟩ := s
      exact ⟨i, .done r, by omega⟩
    · exact ⟨_, .step r s, by omega⟩

end Silmaril.Proofs.SSA.UnconditionalConsequence
