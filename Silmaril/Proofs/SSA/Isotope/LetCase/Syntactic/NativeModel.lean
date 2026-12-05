module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Unitors

/-! # Proofs: the native Freyd combinators on representatives

`extend` (duplicate, then left-whisker) evaluates a computation while keeping
its input: `let₁ (pair x x) (x₁ ◁ a)` is `let₁ a (pair x₁ x₀)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.NativeModelProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem extend_term {R A : τ} {a : Tm Empty Φ 1} (ha : HasType Φ Γ₀ (.snoc .nil R) a A) :
    Eqv pe Γ₀ (.snoc .nil R) (.let₁ (.pair (.bv 0) (.bv 0)) (Tm.underBinder (leftTm a)))
      (.let₁ a (.pair (.bv 1) (.bv 0))) (product R A) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  have e := WhiskerProofs.let_left_pair pe (Z := R) ha (HasType.bv (β := .snoc .nil R) (ι := 0))
    (.bv (ι := 0)) .bv .bv
  rwa [UnitorProofs.bsubst_bv_zero_one] at e

theorem bind_term {R A B : τ} {a : Tm Empty Φ 1} {g : Tm Empty Φ 1}
    (ha : HasType Φ Γ₀ (.snoc .nil R) a A) (hg : HasType Φ Γ₀ (.snoc .nil (product R A)) g B) :
    Eqv pe Γ₀ (.snoc .nil R) (.let₁ (.let₁ a (.pair (.bv 1) (.bv 0))) (Tm.underBinder g))
      (.let₁ a (.let₁ (.pair (.bv 1) (.bv 0)) (Tm.underBinder (Tm.underBinder g)))) B :=
  .ax (.sequencing (.bindLet _ _ _)) (.let₁ (.let₁ ha (.pair (.bv (ι := 1)) .bv)) (HasType.underBinder hg))
    (.let₁ ha (.let₁ (.pair (.bv (ι := 1)) .bv) (HasType.underBinder (HasType.underBinder hg))))

end Silmaril.Isotope.LetCase.Syntactic.NativeModelProofs
