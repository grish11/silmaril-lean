module

public import Silmaril.SSA.AssertionPowerset.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

public section

namespace Silmaril.SSA.AssertionPowerset.Proofs

open OmegaCompletePartialOrder
open Silmaril.Relational.UB

universe u
variable {D H X Y Z : Type u}

theorem iter_eq_dagger (g : D × X → Beh H (Y ⊕ X)) (d : D) (x : X) :
    (contMonad H).iter g (d, x) = dagger (fun z => g (d, z)) x := by
  let M := contMonad H
  have mono := (M.iterF_cont g).monotone
  let C := SSA.Dom.iterChain (M.iterF g) mono
  have cn (n : Nat) (a : X) : C n (d, a) = approx (fun z => g (d, z)) n a := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [show C (n + 1) = M.iterF g (C n) from SSA.Dom.iterChain_succ ..]
      change seq (g (d, a)) (Sum.elim ret fun z => C n (d, z)) = _
      rw [funext ih]
      rfl
  change SSA.Dom.lfp (M.iterF g) (d, x) = _
  rw [SSA.Dom.lfp_eq _ mono]
  funext h
  let chain : Chain (Catastrophic (Y × H)) := (C.map (Pi.evalOrderHom (d, x))).map (Pi.evalOrderHom h)
  change ωSup chain = _
  have sup : ωSup chain = ⨆ n, chain n :=
    le_antisymm (ωSup_le _ _ (le_iSup _)) (iSup_le (le_ωSup chain))
  rw [sup]
  exact iSup_congr fun n => congrFun (cn n x) h

theorem approx_mono (c : X → Beh H (Y ⊕ X)) : Monotone (approx c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    intro x
    exact seq_mono le_rfl (fun z => by cases z with
      | inl => exact le_rfl
      | inr a => exact ih a)

theorem dagger_fix (c : X → Beh H (Y ⊕ X)) (x : X) :
    dagger c x = seq (c x) (Sum.elim ret (dagger c)) := by
  let g : PUnit × X → Beh H (Y ⊕ X) := fun p => c p.2
  have it (z : X) : (contMonad H).iter g (PUnit.unit, z) = dagger c z :=
    iter_eq_dagger g _ z
  rw [← it x, SSA.ContMonad.iter_apply]
  change seq (c x) (Sum.elim ret fun a => (contMonad H).iter g (PUnit.unit, a)) = _
  rw [funext it]

theorem dagger_le (c : X → Beh H (Y ⊕ X)) (k : X → Beh H Y)
    (h : ∀ x, seq (c x) (Sum.elim ret k) ≤ k x) : dagger c ≤ k := by
  have hn (n : Nat) : approx c n ≤ k := by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      intro x
      refine (seq_mono le_rfl ?_).trans (h x)
      rintro (y | a)
      · exact le_rfl
      · exact ih a
  exact fun x w => iSup_le fun n => hn n x w

theorem dagger_fault (c : X → Beh H (Y ⊕ X)) (x : X) (h : H) :
    dagger c x h = ⊤ ↔ ∃ n, approx c n x h = ⊤ := by
  classical
  have bound := wp_iSup (fun n => approx c n x h) (fun _ => True)
  simp only [Catastrophic.wp_true_iff] at bound
  simpa [dagger] using not_congr bound

end Silmaril.SSA.AssertionPowerset.Proofs
