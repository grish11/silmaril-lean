module

public import Silmaril.SSA.SequentialFoundations.Separation.Defs
import Silmaril.Proofs.SSA.SequentialFoundations.Separation

/-! # Signature restrictions in Neel Krishnaswami's two separation results -/

@[expose] public section

namespace SSA.SequentialFoundations

variable {S : Sig}

/-- Krishnaswami's separation argument works for any relational interpretation. -/
theorem separated (I : Interp S TypeModel.rel.{0}) :
    ¬ Eqv (Tm.inl .unit : Tm S .imp [] (.sum .unit .unit)) (.inr .unit) :=
  Proofs.separated I

theorem collapse_iter {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ .zero) (a b : Tm S .imp Γ A) :
    Eqv a b :=
  Proofs.collapse_iter v a b

theorem collapse_lab {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (v : Tm S .pure Γ .zero)
    (a b : LTm S Γ L P) : LEqv a b :=
  Proofs.collapse_lab v a b

theorem collapse_value {U : EEC.Side S} {Γ : EEC.Ctx S} {A : EEC.VTy S.Base}
    (v : EEC.Val S Γ .zero) (a b : EEC.Val S Γ A) : EEC.VEq U a b :=
  Proofs.collapse_value v a b

theorem collapse_computation {U : EEC.Side S} {Γ : EEC.Ctx S} {Δ : EEC.Stoup S} {P : EEC.CTy S.Base}
    (v : EEC.Val S Γ .zero) (a b : EEC.Cmp S Γ Δ P) : EEC.CEq U a b :=
  Proofs.collapse_computation v a b

/-- Both separation conclusions fail without a condition on the signature. -/
theorem inconsistent_injections (U : EEC.Side inconsistent) :
    Eqv (Tm.inl .unit : Tm inconsistent .imp [] (.sum .unit .unit)) (.inr .unit) ∧
    EEC.CEq U (.tens (.inl .unit) .star : EEC.Cmp inconsistent [] none (.F (.sum .unit .unit)))
      (.tens (.inr .unit) .star) :=
  ⟨collapse_iter (.pop () .unit) _ _, collapse_computation (.pop () .unit) _ _⟩

end SSA.SequentialFoundations
