module

public import Silmaril.SSA.UnconditionalConsequence.Scan

/-! # A pure scan with no finite exit absorbs every postcomputation -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.UnconditionalConsequence Scan

universe u
variable {D A B : Type u} (K : IndexedElgotFreyd.{u} (Type u)) (start : D → A) (δ : A → B ⊕ A)

private abbrev Never := {a : A // ¬ ∃ b, Exits δ a b}

private theorem successor (x : Never δ) : ∃ y : Never δ, δ x.val = .inr y.val := by
  cases e : δ x.val with
  | inl b => exact (x.property ⟨b, .done e.symm⟩).elim
  | inr a =>
    have n : ¬ ∃ b, Exits δ a b := by
      rintro ⟨b,t⟩
      exact x.property ⟨b, .step e.symm t⟩
    exact ⟨⟨a,n⟩, rfl⟩

private noncomputable def next : D × Never δ ⟶ Never δ :=
  ↾fun p => (successor δ p.2).choose

private noncomputable def spin : K.Hom (D × Never δ) (B ⊕ Never δ) :=
  K.pure (next δ ≫ Distributive.inr B (Never δ))

private def forget : D × Never δ ⟶ A := ↾fun p => p.2.val

private theorem simulation :
    K.iter (spin (D := D) K δ) =
      K.reidx (lift (fst D (Never δ)) (forget δ)) (K.iter (body K δ)) := by
  apply K.iter_unif (forget δ)
  rw [spin, K.pure_bind, K.lift_inr_case, K.reidx_pure, body, K.reidx_pure]
  apply congrArg K.pure
  apply ConcreteCategory.hom_ext
  intro p
  exact (successor δ p.2).choose_spec.symm

private theorem spin_bind (h : K.Hom (D × B) B) :
    K.bind (K.iter (spin K δ)) (K.reidx (fst D (Never δ) ▷ B) h) = K.iter (spin K δ) := by
  rw [K.iter_bind, spin, K.pure_bind, K.lift_inr_case, K.reidx_pure]
  rfl

theorem absorb (d : D) (no : ¬ ∃ b, Exits δ (start d) b) (h : K.Hom (D × B) B) :
    point K d (K.bind (once K start δ) h) = point K d (once K start δ) := by
  let x : PUnit.{u+1} ⟶ D × Never δ := ↾fun _ => (d, ⟨start d, no⟩)
  have t := congrArg (K.reidx x) (spin_bind K δ h)
  rw [simulation, K.reidx_bind, K.reidx_reidx, K.reidx_reidx] at t
  rw [point, point, once, K.reidx_bind, K.reidx_reidx]
  exact t

theorem divergent (d : D) (no : ¬ ∃ b, Exits δ (start d) b) :
    point K d (repeated K start δ) = point K d (once K start δ) := by
  rw [repeated, K.iter_fix, repeatedBody, K.bind_assoc, K.reidx_bind, K.reidx_reidx]
  change point K d (K.bind (K.reidx (𝟙 D) (once K start δ)) _) = _
  rw [K.reidx_id]
  exact absorb K start δ d no _

end Silmaril.Proofs.SSA.UnconditionalConsequence
