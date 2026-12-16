module

public import Silmaril.SSA.CalculiTranslations.Defs

public section

namespace SSA.CalculiTranslations.Proofs

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

variable {L : S.LTy} {Δ : Ctx S}

theorem Cren_affine (a : Tm S ε Γ A) (ρ : Ren Γ Δ) : Affine L (a.Cren ρ) := by
  induction a generalizing Δ L with
  | var | unit => exact .subst _
  | abort _ i => exact (i ρ).comp (.abort _)
  | pop _ _ i | inl _ i | inr _ i =>
    exact (i ρ).comp ((Affine.bind _).comp (.ren _))
  | eop f _ i => exact (i ρ).comp ((Affine.op f _).comp (.ren _))
  | let_ _ _ i j => exact (i ρ).comp ((j ρ.lift).comp (.ren _))
  | pair _ _ i j =>
    exact (i ρ).comp ((j (ρ.comp Ren.wk)).comp ((Affine.bind _).comp (.ren _)))
  | letpair _ _ i j =>
    exact (i ρ).comp ((Affine.split _).comp ((j (ρ.comp Ren.wk).lift.lift).comp (.ren _)))
  | case _ _ _ i _ _ => exact (i ρ).comp ((Affine.join _).comp (.ren _))
  | iter _ _ i _ => exact (i ρ).comp ((Affine.loop _ _).comp (.ren _))

private theorem uses_ren {P : S.CTy} (t : LTm S Γ L P) (ρ : Ren Γ Δ) :
    uses (t.ren ρ) = uses t := by
  induction t generalizing Δ <;> simp_all [LTm.ren, uses]

private theorem uses_subst {P : S.CTy} (t : LTm S Γ L P) (σ : Subst Γ Δ) :
    uses (t.subst σ) = uses t := by
  induction t generalizing Δ <;> simp_all [LTm.subst, uses]

theorem Affine.uses_le {f : Reg S Γ L → Reg S Δ L} (hf : Affine L f) (r : Reg S Γ L) :
    uses (f r) ≤ uses r := by
  induction hf with
  | comp _ _ i j => exact Nat.le_trans (i _) (j r)
  | ren ρ => exact Nat.le_of_eq (uses_ren r ρ)
  | subst σ => exact Nat.le_of_eq (uses_subst r σ)
  | abort => exact Nat.zero_le _
  | bind | split | op | join | loop => exact Nat.le_refl _

end SSA.CalculiTranslations.Proofs
