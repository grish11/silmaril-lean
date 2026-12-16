module

public import Silmaril.SSA.TypedCompleteness.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Retraction

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Proofs

open Nom Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
variable {Sg : Specs (model N)} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {r s : Reg sig Γ l} {ε δ : Fx} {m : Mode}

theorem encode_typing (h : Der Sg (effects N) (.reg m L (realize (model N) r) P ε)) :
    Der Sg (effects N) (.reg m (tagged L) (realize (model N) (encode r)) P ε) :=
  .sletReg (typed_unpack L) (h.narrowReg (SubD.set_one _))

-- Only the first child of the inner stoup let is in scope for substitution.
-- Thus both terms in stoup beta can be typed with the unchanged derivation of r.
theorem decode_encode (h : Der Sg (effects N) (.reg .part L (realize (model N) r) P ε)) :
    Der Sg (effects N) (.eqReg L (realize (model N) (decode l (encode r))) (realize (model N) r) P) := by
  refine .effEq (L := L.set .one) ?_ (LTyR.set_set _ _ _)
  have hr := h.narrowReg (SubD.set_one L)
  have hc := Der.sletReg (typed_pack L) (encode_typing h)
  have e : (realize (model N) (encode r)).ssubst (realize (model N) (LTm.pack l .stoup)) =
      .slet (realize (model N) (LTm.unpack l (LTm.pack l .stoup))) (realize (model N) r) := by
    rw [realize_ssubst, encode, LTm.ssubst, LTm.unpack_ssubst, LTm.stoup_ssubst, realize]
  obtain ⟨hu, he⟩ := unpack_pack (Sg := Sg) L
  have hb := Der.stoupBetaReg hc (e.symm ▸ Der.sletReg hu hr)
  rw [e] at hb
  refine .transReg hb (.transReg (.congSletReg he hr.reflReg) ?_)
  have hid : (realize (model N) r).ssubst .stoup = realize (model N) r := by
    change (realize (model N) r).ssubst (realize (model N) .stoup) = _
    rw [realize_ssubst, LTm.ssubst_stoup]
  have hunit := Der.stoupBetaReg (Der.sletReg .stoup hr) (hid.symm ▸ hr)
  rwa [hid] at hunit

theorem encode_equation (h : Der Sg (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P)) :
    Der Sg (effects N)
      (.eqReg (tagged L) (realize (model N) (encode r)) (realize (model N) (encode s)) P) :=
  .congSletReg (typed_unpack L).reflLab (h.effEq (LTyR.set_set L .one .none).symm)

theorem encode_iff
    (hr : Der Sg (effects N) (.reg .part L (realize (model N) r) P ε))
    (hs : Der Sg (effects N) (.reg .part L (realize (model N) s) P δ)) :
    Der Sg (effects N)
      (.eqReg (tagged L) (realize (model N) (encode r)) (realize (model N) (encode s)) P) ↔
    Der Sg (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) := by
  refine ⟨fun e => ?_, encode_equation⟩
  have d := (Der.congSletReg (typed_pack L).reflLab e).effEq (LTyR.set_set L .one .none)
  exact .transReg (decode_encode hr).symmReg (.transReg d (decode_encode hs))

theorem of_tagged (h : CompleteAt (tagged L) P) : CompleteAt L P := by
  intro r s ε δ gr gs hr hs e
  exact (encode_iff hr hs).mp (h (encode r) (encode s) ε δ (encode_straight gr)
    (encode_straight gs) (encode_typing hr) (encode_typing hs) ((encode_valid L r s P).mpr e))

end SSA.TypedCompleteness.Proofs
