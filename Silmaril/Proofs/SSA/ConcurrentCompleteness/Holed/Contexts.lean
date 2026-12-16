module

public import Silmaril.SSA.ConcurrentCompleteness.Holed.Defs
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Map
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Holed.Simulation

/-! Substitution for programs that inspect the filling on unconstrained branches.
The induction adapts Neel Krishnaswami's P4 proof in Thread/PoolHoles.lean. -/

public section

namespace SSA.ConcurrentCompleteness.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 Fml W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {ty : HoleTy 𝔸 W Fml H}
  {X : Type u} [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- Additional known names can be used with any monotone weakening of the postconditions. -/
theorem holed_weaken (h : Holed M sem ty Φ Q Sp D p) :
    ∀ {G Q' Sp'}, D ⊆ G → Monotone Q' → Monotone Sp' →
      (∀ E, Q E ⊆ Q' E) → (∀ E, Sp E ⊆ Sp' E) → Holed M sem ty Φ Q' Sp' G p := by
  induction h <;> intro G Q' Sp' hG hQ hS hq hs
  case tree hc =>
    exact .tree (hc.weaken hG (fun _ _ he => (hq _).trans (hQ he))
      (fun _ _ he => (hs _).trans (hS he)))
  case hole hj hp hγ hp₁ hr =>
    exact .hole hj hp (hγ.trans hG) (hp₁.trans hG) (fun E => (hr E).trans (hq E))
  case bind hm _ hk hf _ hc ih _ =>
    exact .bind hm (fun _ _ h => hS h) (hk.trans hG) hf
      (ih hG (fun _ _ he => hm _ _ he) monotone_const (fun _ => subset_rfl) (fun _ => subset_rfl))
      (fun E z p he hz hp => .conseq (hc E z p (hG.trans he) hz hp) hq hs)
  case fork hp hpc hj hK ha hsup _ _ ihc ihp =>
    refine .fork hp hpc hj (hK.trans hG) (ha.mono (Finset.coe_subset.mpr hG)) hsup ?_ ?_
    · exact fun a ha pc pp hc hj => ihc a (fun hx => ha (hG hx)) pc pp hc hj
        (Finset.insert_subset_insert _ hG) monotone_const monotone_const
        (fun _ => subset_rfl) (fun _ => subset_rfl)
    · exact fun a ha pc pp v hc hj hv => ihp a (fun hx => ha (hG hx)) pc pp v hc hj hv
        (Finset.insert_subset_insert _ hG) hQ hS hq hs
  case loop hJ hsC hC hc ha hm _ =>
    exact .conseq (.loop hJ (hsC.trans hG) hC hc (ha.mono (Finset.coe_subset.mpr hG))
      (hJ _ _ hG hm)) hq hs
  case conseq _ hu hv ih =>
    exact ih hG hQ hS (fun E => (hu E).trans (hq E)) (fun E => (hv E).trans (hs E))

end SSA.ConcurrentCompleteness.Proofs
