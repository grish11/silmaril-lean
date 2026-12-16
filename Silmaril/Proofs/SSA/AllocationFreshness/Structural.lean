module

public import Silmaril.SSA.AllocationFreshness.Defs

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

variable {L K : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {t u : RTm (model N) Γ l .reg}

/-- Strengthen the input and widen the set of admitted post-heaps. -/
theorem Proofs.mono (h : Bounded L t P) (sub : Q.Entails P)
    (post : ∀ γ a, L.at γ a ⊆ K.at γ a) : Bounded K t Q := by
  intro v r e a ha
  obtain ⟨k, hk⟩ := h v r e a ha
  refine ⟨k, fun γ w hw => ?_⟩
  obtain ⟨D, hd, hf⟩ := hk γ w (sub γ hw)
  exact ⟨D, hd, fun x hx hx' => post γ _ (hf x hx hx')⟩

/-- A finite alternative takes the larger of the two bounds. -/
theorem Proofs.union (hp : Bounded L t P) (hq : Bounded L t Q) :
    Bounded L t (P.or Q) := by
  intro v r e a ha
  obtain ⟨k, hk⟩ := hp v r e a ha
  obtain ⟨j, hj⟩ := hq v r e a ha
  refine ⟨max k j, ?_⟩
  rintro γ w (hw | hw)
  · obtain ⟨D, h, hh⟩ := hk γ w hw
    exact ⟨D, h.trans (le_max_left ..), hh⟩
  · obtain ⟨D, h, hh⟩ := hj γ w hw
    exact ⟨D, h.trans (le_max_right ..), hh⟩

/-- Separating off a frame preserves the bound, even when the frame
itself has arbitrarily large support. -/
theorem Proofs.frame (h : Bounded L t P) (F : Assn (model N) Γ) :
    Bounded (L.star F) t (P.star F) := by
  intro v r e a ha
  obtain ⟨k, hk⟩ := h v r e a ha
  refine ⟨k, ?_⟩
  rintro γ w ⟨p, g, hp, hg, hj⟩
  obtain ⟨D, hd, hf⟩ := hk γ p hp
  refine ⟨D, hd, fun x hx hx' => ?_⟩
  rw [Heap.join_dom hj, Finset.mem_union, not_or] at hx
  rw [LTyR.at_star]
  exact ⟨_, g, hf x hx.1 hx', hg, Heap.join_set hj hx.2 _⟩

/-- Existential elimination can change the exceptional names but
retains a uniform bound on their number. -/
theorem Proofs.hide {A : sig.Ty} {R : Assn (model N) (A :: Γ)}
    (h : Bounded L.wk t.wk R) : Bounded L t R.ex := by
  rintro v r rfl a ha
  obtain ⟨k, hk⟩ := h v.wk (r.ren Ren.wk.lift) rfl (fun δ => a δ.1) (by
    rintro ⟨γ, b⟩ x
    rw [RTm.den_ren, Model.renEnv_lift, Model.renEnv_wk, ha])
  refine ⟨k, ?_⟩
  rintro γ w ⟨b, hb⟩
  obtain ⟨D, hd, hf⟩ := hk (γ, b) w hb
  refine ⟨D, hd, fun x hx hx' => ?_⟩
  have hm := hf x hx hx'
  rw [LTyR.at_wk, Tm.wk, Model.val_ren, Model.renEnv_wk] at hm
  exact hm

end SSA.AllocationFreshness
