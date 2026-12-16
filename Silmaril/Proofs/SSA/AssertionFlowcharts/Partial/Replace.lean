module

public import Silmaril.SSA.AssertionFlowcharts.Partial.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.Partial.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} (I : Model N S W) {Γ : Ctx S} {l : S.LTy} {k : S.CTy} {A : S.Ty}

private theorem var_eq (x : Var Γ A) (γ : I.env Γ) :
    (faulting I).var x γ = I.var x γ := by
  induction x <;> simp_all only [Model.var]

private theorem val_eq : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (γ : I.env Γ) →
    (faulting I).val v γ = I.val v γ
  | _, _, .var x, γ => by simp only [Model.val, var_eq]
  | _, _, .unit, _ => rfl
  | _, _, .pop _ v, γ => by simp only [Model.val, val_eq v γ]
  | _, _, .let_ v w, γ => by simp only [Model.val, val_eq v γ, val_eq w]
  | _, _, .pair v w, γ => by simp only [Model.val, val_eq v γ, val_eq w γ]
  | _, _, .letpair v w, γ => by simp only [Model.val, val_eq v γ, val_eq w]
  | _, _, .inl v, γ => by simp only [Model.val, val_eq v γ]
  | _, _, .inr v, γ => by simp only [Model.val, val_eq v γ]
  | _, _, .case v r s, γ => by
    simp only [Model.val, val_eq v γ]
    cases I.val v γ with
    | inl a => exact val_eq r (γ, a)
    | inr b => exact val_eq s (γ, b)
  | _, _, .abort v, γ => (I.val v γ).elim

theorem tree_eq (t : LTm S Γ l k) (γ : I.env Γ) :
    (realize (faulting I) t).den γ = (realize I t).den γ := by
  induction t <;> simp_all only [realize, RTm.den, val_eq] <;> try rfl
  case pair => funext e; cases e <;> rfl
  case case v r s hr hs => cases I.val v γ <;> rfl
  case slet c t s ht hs => cases c <;> simp only [RTm.den, ht, hs]

end Silmaril.SSA.AssertionFlowcharts.Partial.Proofs
