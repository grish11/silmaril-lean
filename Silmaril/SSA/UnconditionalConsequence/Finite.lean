module

public import Silmaril.SSA.UnconditionalConsequence.Monadic
import Silmaril.Proofs.SSA.UnconditionalConsequence.Finite

/-! # Finite input types suffice for unconditional rescan elimination -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

open _root_.SSA _root_.SSA.CalculiTranslations.Factorial
universe u

namespace Scan

variable {D A B : Type u} (K : IndexedElgotFreyd.{u} (Type u))

/-- The empty and binary coproduct laws suffice for extensionality
in a finite input context. The result type can be arbitrary. -/
theorem finite_ext [Finite D] (f g : K.Hom D B) (h : ∀ d, point K d f = point K d g) : f = g :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.finite_ext K f g h

/-- The state space can be infinite and δ need not terminate. -/
theorem finite_input [Finite D] (start : D → A) (δ : A → B ⊕ A) :
    repeated K start δ = once K start δ :=
  finite_ext K _ _ (pointwise K start δ)

end Scan

/-- In particular this rewrite is sound in every categorical
background if the arithmetic sort is a finite machine type. -/
theorem Rescan.of_finite {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)
    [Finite (I.ty number)] : Rescan.categorical.Sat ⟨K, I⟩ Rescan.rewrite := by
  rw [Rescan.sat_iff]
  have : Finite (I.ctx [number]) := inferInstanceAs (Finite (PUnit.{u+1} × I.ty number))
  exact Scan.finite_ext K _ _ (Rescan.pointwise I)

end Silmaril.SSA.UnconditionalConsequence
