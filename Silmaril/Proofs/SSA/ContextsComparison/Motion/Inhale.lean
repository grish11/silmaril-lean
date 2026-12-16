module

public import Silmaril.SSA.ContextsComparison.Motion.Defs

/-! # Exchange and absorption of havoc along moving frames -/

public section

namespace SSA.ContextsComparison.Motion.Proofs

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
variable {I : Type} {El : I → Type} [∀ i, Nominal 𝔸 (El i)] {M : Machine 𝔸 S W}

local notation "G" => ghostSig 𝔸 S El W
local notation "gm" => Machine.withGhostT El M

variable {a : (ghostSig 𝔸 S El W).Act} {i : I} {Q : Fam 𝔸 (El i) W}
  {D : Finset 𝔸} {h p u : W}

private theorem add_then_act (hW : NomSepAlg.W1 𝔸 W) (hI : (gm).NoInvent) (la : (gm).LocalAct a)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (ok : (gm).step a h ≠ none) :
    (gm).CommAt (inhA S i Q) a D h := by
  intro B (x : El i) w C y w' O P inhale hx sx dx act hy sy dy
  rw [withGhostT_step_inhale] at inhale
  obtain rfl := Option.some.inj inhale
  obtain ⟨p, hp, j, bx⟩ := inhaleSet_mk hW hx sx (by fin_names)
  have da : Disjoint C (supp a) := by fin_names
  have dw : Disjoint C (supp w) := by fin_names
  obtain ⟨v, j'⟩ := la.frame ok j act hy sy da dw
  obtain ⟨O', act', hy'⟩ := la.persAct.move ok j act hy sy da dw j' (join_emp h) (join_emp v)
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
  have n := hI a h O' act' _ hy'
  rw [Res.supp_mk, supp_prod] at n
  have d : Disjoint B (supp y ∪ supp v) := by
    simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_union] at n
    fin_names
  refine ⟨v, O', _, act', hy', withGhostT_step_inhale Q v, ?_, ?_, ?_, ?_⟩
  · exact ⟨x, p, w', hp, j', bx ▸ d.mono_right Finset.subset_union_right, by rw [bx]; rfl⟩
  · exact d.mono_right Finset.subset_union_left
  · change B ⊆ supp (x, w')
    rw [bx, supp_prod, supp_prod, hW _ _ _ j']
    exact Finset.sdiff_subset.trans (Finset.union_subset_union_right Finset.subset_union_right)
  · rw [supp_prod, hW _ _ _ j'] at sy
    rw [hW _ _ _ j] at dw
    rw [supp_prod]
    fin_names

private theorem act_then_add (hW : NomSepAlg.W1 𝔸 W) (la : (gm).LocalAct a)
    (nf : NoFree gm a) (hQ : supp Q ⊆ D) (ok : (gm).step a h ≠ none) :
    (gm).CommAt a (inhA S i Q) D h := by
  intro B x w C (y : El i) w' O P act hx sx dx inhale hy sy dy
  rw [withGhostT_step_inhale] at inhale
  obtain rfl := Option.some.inj inhale
  obtain ⟨p, hp, j, cy⟩ := inhaleSet_mk hW hy sy (by fin_names)
  have da : Disjoint B (supp a) := by fin_names
  have dh : Disjoint B (supp h) := by fin_names
  have d : Disjoint B (supp y ∪ supp p) := by
    rw [supp_prod] at cy
    rw [cy] at dy
    simp only [Finset.disjoint_left, Finset.mem_sdiff, Finset.mem_union] at dy
    fin_names
  obtain ⟨v, j'⟩ := nf h emp h B x w w ok (join_emp _) (step_op_iff.2 ⟨O, x, act, hx, sx, da, dh, rfl⟩)
    (join_emp _) p ⟨w', j⟩
  obtain ⟨O', act', hx'⟩ := la.persAct.move ok (join_emp _) act hx sx da dh (join_emp _)
    j' j (d.mono_right Finset.subset_union_right)
  refine ⟨v, _, O', withGhostT_step_inhale Q h, ?_, act', hx', d.mono_right Finset.subset_union_left, ?_, ?_⟩
  · exact ⟨y, p, v, hp, j', cy ▸ (show Disjoint C (supp h) by fin_names), by rw [cy]; rfl⟩
  · rw [supp_prod, hW _ _ _ j]
    rw [supp_prod] at sx
    exact sx.trans (Finset.union_subset_union_right Finset.subset_union_left)
  · change C ⊆ supp (y, v)
    rw [cy, supp_prod, supp_prod, hW _ _ _ j']
    exact Finset.sdiff_subset.trans (Finset.union_subset_union_right Finset.subset_union_right)

/-- Inhale can cross a local action that never enables an incompatible
frame. The two orders return the action result. No availability or
determinacy assumption is made on the inhaled family. -/
theorem exchange_inhale (hW : NomSepAlg.W1 𝔸 W) (hI : (gm).NoInvent)
    (la : (gm).LocalAct a) (nf : NoFree gm a) (ok : (gm).step a h ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (two (inhA S i Q) a fun _ y => y) (two a (inhA S i Q) fun y _ => y) h := by
  have nq : supp (inhA S i Q) ⊆ D := by rw [ActSig.supp_act]; exact hQ
  have pd := withGhostT_persAct_inhale (M₀ := M) hW Q
  have nd : (gm).step (inhA S i Q) h ≠ none := by
    rw [withGhostT_step_inhale]
    exact Option.some_ne_none _
  apply agreeNom_iff.2
  constructor
  · refine refNom_two_delay hI hW (fun _ _ _ => rfl) nq ha hh pd la.persAct nd ok
      (fun _ _ hj => add_then_act hW hI la hQ ha (la.safe ok hj)) ?_
    intro g w B x w' h' j step j' g' room
    obtain ⟨p, _, hj, _⟩ := inhale_step_part hW j step j'
    exact room_of_join hj g' room
  · exact refNom_two_delay hI hW (fun _ _ _ => rfl) ha nq hh la.persAct pd ok nd
      (fun _ _ hj => act_then_add hW la nf hQ (la.safe ok hj)) (fun g w B x w' h' => nf h g w B x w' h' ok)

end SSA.ContextsComparison.Motion.Proofs
