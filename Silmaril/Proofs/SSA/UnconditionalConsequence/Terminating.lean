module

public import Silmaril.SSA.UnconditionalConsequence.Scan

/-! # Finite runs force a pure return in any background -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.UnconditionalConsequence Scan

universe u
variable {D A B : Type u} (K : IndexedElgotFreyd.{u} (Type u)) (start : D → A) (δ : A → B ⊕ A)

theorem exits_pure (d : D) {a : A} {b : B} (e : Exits δ a b) :
    point K (d,a) (K.iter (body K δ)) = K.pure (↾fun _ => b) := by
  induction e with
  | @done a b e =>
    change Sum.inl b = δ a at e
    rw [point, K.iter_fix, body, K.pure_bind, K.reidx_reidx]
    change K.reidx (↾fun _ => ((d,a), δ a)) _ = _
    rw [← e]
    exact (K.lift_inl_case (↾fun _ => (d,a)) (↾fun _ => b) _ _).trans (K.reidx_pure _ _)
  | @step a x b e _ ih =>
    change Sum.inr x = δ a at e
    rw [point, K.iter_fix, body, K.pure_bind, K.reidx_reidx]
    change K.reidx (↾fun _ => ((d,a), δ a)) _ = _
    rw [← e]
    exact (K.lift_inr_case (↾fun _ => (d,a)) (↾fun _ => x) _ _).trans
      ((K.reidx_reidx _ _ _).trans ih)

theorem terminating (d : D) {b : B} (h : Exits δ (start d) b) :
    point K d (repeated K start δ) = point K d (once K start δ) := by
  let v : PUnit.{u+1} ⟶ D := ↾fun _ => d
  have e : K.reidx v (once K start δ) = K.pure (↾fun _ => b) :=
    (K.reidx_reidx _ _ _).trans (exits_pure K δ d h)
  have same : K.reidx (v ▷ A) (repeatedBody K start δ) = K.reidx (v ▷ A) (body K δ) := by
    have get : K.reidx (v ▷ A) (K.reidx (↾Prod.fst) (once K start δ)) =
        K.reidx (↾Prod.fst) (K.reidx v (once K start δ)) := by
      rw [K.reidx_reidx, K.reidx_reidx]; rfl
    rw [repeatedBody, K.reidx_bind, get, e, K.reidx_pure, K.pure_bind, body,
      K.reidx_pure, K.reidx_pure, K.reidx_pure]
    rfl
  have it := (K.reidx_iter v (repeatedBody K start δ)).trans
    ((congrArg K.iter same).trans (K.reidx_iter v (body K δ)).symm)
  have t := congrArg (K.reidx (init (fun _ : PUnit.{u+1} => start d))) it
  rw [K.reidx_reidx, K.reidx_reidx] at t
  rw [point, point, repeated, once, K.reidx_reidx, K.reidx_reidx]
  exact t

end Silmaril.Proofs.SSA.UnconditionalConsequence
