module

public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Silmaril.Proofs.SSA.HigherEEC.AlgebraSums

/-! # Products and coproducts for structural EEC computation types -/

public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory Limits
universe u v w
variable {C : Type u} [Category.{v} C] (T : CategoryTheory.Monad C)

theorem algebraProducts [HasProducts.{w} C] : HasProducts.{w} T.Algebra :=
  fun _ => ⟨fun D => Monad.hasLimit_of_comp_forget_hasLimit D⟩

/-- Take the free algebra on the coproduct of the carriers, then impose the
relations from the individual algebra actions. No strength is needed. -/
theorem algebraSums [HasCoproducts.{w} C] [HasCoequalizers T.Algebra] :
    HasCoproducts.{w} T.Algebra :=
  Silmaril.Proofs.SSA.HigherEEC.AlgebraSums.coproducts

end Silmaril.SSA.HigherEEC.Structural
