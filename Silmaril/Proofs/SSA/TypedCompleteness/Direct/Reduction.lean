module

public import Silmaril.SSA.FootprintCompleteness.Thms
public import Silmaril.Proofs.SSA.TypedCompleteness.Direct.Flatten
public import Silmaril.Proofs.SSA.TypedCompleteness.Permissive.Reduction

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Direct.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}


open Silmaril.SSA.AssertionCompleteness (heapStraight)
open Silmaril.SSA.RestrictiveExits.Sequential (rewrite_partial)
open Permissive.Proofs (embed_eq lift_real)
open Existing.Proofs (sound)
open FootprintCompleteness (bare_iff)

variable {l : sig.LTy} {r s : Reg sig Γ l} {P : Assn (model N) Γ}
  {L : LTyR (model N) Γ l} {ε : Fx} {μ : Mode}

theorem rewrite (eq : LEqv r s)
    (d : Der (specs N) (effects N) (.reg μ L (realize (model N) r) P ε)) :
    Der (specs N) (effects N) (.reg .part L (realize (model N) s) P ε) ∧
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) := by
  refine ⟨?_, lift_real eq d⟩
  rw [← embed_eq] at d ⊢
  exact rewrite_partial eq d

-- Route the direct block back into the original exit interface.
theorem route {u : Reg sig Γ (.arr l.erase)} (e : LEqv (encode r) u)
    (h : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε)) :
    Der (specs N) (effects N)
      (.eqReg L (realize (model N) r) (realize (model N) (decode l u)) P) := by
  have a := (rewrite e (encode_typing h)).2
  have b := Der.congSletReg (typed_pack (m := .part) L).reflLab a
  exact (decode_encode h).symmReg.transReg (.effEq b (LTyR.set_set _ _ _))

theorem typedC2_iff_blocks : TypedC2 N ↔ BlockC2 N := by
  constructor
  · intro hc Γ A d n e m P r s hr hs dt ds ha
    obtain ⟨u, hu, rfl⟩ := hr.real
    obtain ⟨v, hv, rfl⟩ := hs.real
    refine hc _ P u v _ _ hu hv dt ds ((bare_iff hu hv).mpr ?_)
    have self := (bare_iff hu hu).mp (sound dt.reflReg)
    exact fun γ w hw => ⟨(self γ w hw).1, (self γ w hw).2.1, ha γ w hw⟩
  · intro hc
    refine Permissive.typedC2_iff_freePost.mpr ?_
    intro Γ A P r s ε δ hr hs tr ts he
    obtain ⟨u, _, _, hu, ru⟩ := flatten (N := N) hr
    obtain ⟨v, _, _, hv, sv⟩ := flatten (N := N) hs
    obtain ⟨du, eu⟩ := rewrite ru tr
    obtain ⟨dv, ev⟩ := rewrite sv ts
    refine eu.transReg ((hc P _ _ hu hv (du.subEffectReg (Fx.le_none _))
      (dv.subEffectReg (Fx.le_none _)) ?_).transReg ev.symmReg)
    intro γ w hw
    have agree := fun {r s : RTm (model N) Γ (.arr A) .reg} (e : AgreeReg r s P) =>
      e γ w hw _ _ (join_emp w)
    exact (agree (sound eu).2.2).symm.trans ((agree he.2.2).trans (agree (sound ev).2.2))

end SSA.TypedCompleteness.Direct.Proofs
