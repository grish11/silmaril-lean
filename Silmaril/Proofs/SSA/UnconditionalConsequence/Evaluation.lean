module

public import Silmaril.SSA.UnconditionalConsequence.Rewrite

/-! # The native equations compute the two scans -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open Silmaril.SSA.UnconditionalConsequence

open CategoryTheory _root_.SSA _root_.SSA.CalculiTranslations.Factorial
open Silmaril.SSA.CalculusInstitution Freyd.KleisliImage
open Rescan

universe u
variable {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)

private theorem test_eval {Γ : Ctx signature} (x : Var Γ number) :
    I.interpP (test x) = (↾fun d => transition I (I.var x d)) := by
  simp only [test, Interp.interpP, Interp.var_z, Interp.var_s]
  rfl

theorem scan_eval {Γ : Ctx signature} (x : Var Γ number) :
    I.interp (scan x) = Scan.once K (I.var x) (transition I) := by
  rw [scan, Interp.interp, Interp.interp, Interp.interp_up, test_eval, K.pure_bind]
  rfl

private theorem once_reidx {D E A B : Type u} (s : D → A) (δ : A → B ⊕ A) (v : E ⟶ D) :
    K.reidx v (Scan.once K s δ) = Scan.once K (s ∘ v) δ := by
  have e := K.reidx_iter v (Scan.body K δ)
  rw [Scan.body, K.reidx_pure] at e
  have t := congrArg (K.reidx (Scan.init (s ∘ v))) e
  rw [K.reidx_reidx] at t
  rw [Scan.once, K.reidx_reidx]
  exact t

theorem slow_eval :
    I.interp slow = Scan.repeated K (Prod.snd : I.ctx [number] → _) (transition I) := by
  have e : I.interp nested =
      Scan.repeatedBody K (Prod.snd : I.ctx [number] → _) (transition I) := by
    rw [nested, Interp.interp, scan_eval, Interp.interp_up, test_eval,
      Scan.repeatedBody, once_reidx]
    rfl
  rw [slow, Interp.interp, Interp.interp, K.pure_bind, e]
  rfl

end Silmaril.Proofs.SSA.UnconditionalConsequence
