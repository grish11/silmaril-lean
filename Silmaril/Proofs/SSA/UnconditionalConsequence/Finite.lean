module

public import Silmaril.SSA.UnconditionalConsequence.Scan
import Mathlib.Data.Fintype.Option

/-! # Finite contexts are separated by their points -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open CategoryTheory MonoidalCategory _root_.SSA
open Silmaril.SSA.UnconditionalConsequence.Scan

universe u
variable {D E B : Type u} (K : IndexedElgotFreyd.{u} (Type u))

private theorem retract (v : E ⟶ D) (w : D ⟶ E) (e : w ≫ v = 𝟙 D) {f g : K.Hom D B}
    (h : K.reidx v f = K.reidx v g) : f = g := by
  have t := congrArg (K.reidx w) h
  simpa only [IndexedFreyd.reidx_reidx, e, IndexedFreyd.reidx_id] using t

private theorem point_pull (v : E ⟶ D) {f g : K.Hom D B} (h : ∀ d, point K d f = point K d g)
    (x : E) : point K x (K.reidx v f) = point K x (K.reidx v g) := by
  rw [point, point, K.reidx_reidx, K.reidx_reidx]
  exact h (v x)

private abbrev Separated (D B : Type u) :=
  ∀ f g : K.Hom D B, (∀ d, point K d f = point K d g) → f = g

private theorem option_ext (ih : Separated K D B) : Separated K (Option D) B := by
  intro f g h
  let v : PUnit.{u+1} × (PUnit.{u+1} ⊕ D) ⟶ Option D := ↾fun p => p.2.elim (fun _ => none) some
  let w : Option D ⟶ PUnit.{u+1} × (PUnit.{u+1} ⊕ D) := ↾fun x =>
    (.unit, x.elim (.inl .unit) Sum.inr)
  have eq : w ≫ v = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x <;> rfl
  apply retract K v w eq
  apply K.case_ext
  · have t := congrArg (K.reidx (↾Prod.snd : PUnit.{u+1} × PUnit.{u+1} ⟶ _)) (h none)
    rw [point, point, K.reidx_reidx, K.reidx_reidx] at t
    rw [K.reidx_reidx, K.reidx_reidx]
    exact t
  · have e := ih _ _ (point_pull K (↾some) h)
    have t := congrArg (K.reidx (↾Prod.snd : PUnit.{u+1} × D ⟶ _)) e
    rw [K.reidx_reidx, K.reidx_reidx] at t
    rw [K.reidx_reidx, K.reidx_reidx]
    exact t

theorem finite_ext [Finite D] (f g : K.Hom D B) (h : ∀ d, point K d f = point K d g) : f = g := by
  suffices t : Separated K D B from t f g h
  refine Finite.induction_empty_option (P := fun X => Separated K X B) ?_ ?_ (option_ext K) D
  · intro X Y e ih f g h
    apply retract K (↾e) (↾e.symm)
    · exact ConcreteCategory.hom_ext _ _ e.apply_symm_apply
    · exact ih _ _ (point_pull K (↾e) h)
  · intro f g _
    apply retract K (↾Prod.snd : PUnit.{u+1} × PEmpty.{u+1} ⟶ _) (↾fun y => (.unit,y)) rfl
    exact K.abort_ext _ _

end Silmaril.Proofs.SSA.UnconditionalConsequence
