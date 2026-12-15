module

public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

/-- Subsumption to effect `pure` is the identity. -/
theorem Tm.Proofs.up_pure : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (v.up : Tm S .pure Γ A) = v
  | _, _, .var x => by simp [Tm.up]
  | _, _, .pop p a => by simp [Tm.up, Tm.Proofs.up_pure a]
  | _, _, .let_ a b => by simp [Tm.up, Tm.Proofs.up_pure a, Tm.Proofs.up_pure b]
  | _, _, .unit => by simp [Tm.up]
  | _, _, .pair a b => by simp [Tm.up, Tm.Proofs.up_pure a, Tm.Proofs.up_pure b]
  | _, _, .letpair a c => by simp [Tm.up, Tm.Proofs.up_pure a, Tm.Proofs.up_pure c]
  | _, _, .inl a => by simp [Tm.up, Tm.Proofs.up_pure a]
  | _, _, .inr a => by simp [Tm.up, Tm.Proofs.up_pure a]
  | _, _, .case a b c => by simp [Tm.up, Tm.Proofs.up_pure a, Tm.Proofs.up_pure b, Tm.Proofs.up_pure c]
  | _, _, .abort a => by simp [Tm.up, Tm.Proofs.up_pure a]

end SSA
