module

public import Silmaril.Calculi.SSABridge.EEC.Defs

public section

namespace Silmaril.Calculi.SSABridge.Relational.EEC.Proofs

open SSA.TypeModel
open Isotope Isotope.Morphism.SSAIter

universe u

variable {S : SSA.Sig} (I : SSA.EEC.Interp S relElgot.{u})
  {Γ K : SSA.Ctx S} {ε : SSA.Eff} {A : S.Ty} {L : S.LTy} {P : S.CTy}

private theorem heq_iff {X Y : Sort u} {a b : X} {x y : Y} (h : HEq a x) (k : HEq b y) :
    a = b ↔ x = y :=
  ⟨fun e => eq_of_heq (h.symm.trans ((heq_of_eq e).trans k)),
   fun e => eq_of_heq (h.trans ((heq_of_eq e).trans k.symm))⟩

private theorem direct_eq (a b : SSA.Tm S ε Γ A) :
    I.interpC a.E = I.interpC b.E ↔ (direct I).interp a = (direct I).interp b := by
  have transport (t : SSA.Tm S ε Γ A) :
      HEq ((direct I).interp t) (relEquivD.fwd (I.toD.interp t)) :=
    I.toD.map_interp relEquivD (fun _ => relEquivD.fwd_inv _) t
  rw [heq_iff (I.interpC_E a) (I.interpC_E b), heq_iff (transport a) (transport b)]
  exact ⟨congrArg _, relEquivD.fwd_injective⟩

private theorem label_eq (a b : SSA.LTm S Γ L P) :
    I.interpC a.toCmp = I.interpC b.toCmp ↔ (labels I).interpL a = (labels I).interpL b := by
  have transport (t : SSA.LTm S Γ L P) :
      HEq ((labels I).interpL t) (I.toL.mapL relEquivL P (I.toL.interpL t)) :=
    I.toL.map_interpL relEquivL (fun _ => relEquivL.fwd_inv _) t
  rw [heq_iff (transport a) (transport b)]
  have inject : I.toL.mapL relEquivL P (I.toL.interpL a) = I.toL.mapL relEquivL P (I.toL.interpL b) ↔
      I.toL.interpL a = I.toL.interpL b := by
    cases P <;> exact ⟨relEquivL.fwd_injective, congrArg _⟩
  rw [inject, ← heq_iff (I.kform_toCmp a) (I.kform_toCmp b)]
  cases P with
  | reg =>
    let c := I.lab (SSA.EEC.ofLTy L)
    exact ⟨congrArg (SSA.Model.toK₀ (M := relElgot.toModel.dual) c),
      SSA.Model.toK₀_injective (M := relElgot.toModel.dual) c⟩
  | lab M =>
    let c := I.lab (SSA.EEC.ofLTy M)
    let d := I.lab (SSA.EEC.ofLTy L)
    exact ⟨congrArg (SSA.Model.toK (M := relElgot.toModel.dual) c d),
      SSA.Model.toK_injective (M := relElgot.toModel.dual) c d⟩

theorem direct_iff (a b : SSA.Tm S ε Γ A) :
    I.interpC a.E = I.interpC b.E ↔ ∀ γ : (direct I).ctx Γ, ∀ l v,
      jumps (direct I) (toRegion a) γ l v ↔ jumps (direct I) (toRegion b) γ l v :=
  (direct_eq I a b).trans (interp_eq_iff (direct I) a b)

theorem labels_iff (a b : SSA.LTm S Γ L P) :
    I.interpC a.toCmp = I.interpC b.toCmp ↔ ∀ γ : (labels I).ctx (P.ext Γ), ∀ l v,
      jumps (labels I) (labelRegion a) γ l v ↔ jumps (labels I) (labelRegion b) γ l v := by
  rw [label_eq]
  refine Iff.trans ?_ (interp_eq_iff (labels I) a.D b.D)
  cases P with
  | reg => rw [SSA.Interp.interp_D_reg, SSA.Interp.interp_D_reg]
  | lab => rw [SSA.Interp.interp_D_lbl, SSA.Interp.interp_D_lbl]

theorem records_iff (r t : SSA.Reg S Γ (SSA.lty K)) :
    I.interpC r.toCmp = I.interpC t.toCmp ↔ ∀ γ : (labels I).ctx Γ, ∀ l v,
      jumps (labels I) (recordRegion r) γ l v ↔ jumps (labels I) (recordRegion t) γ l v :=
  (label_eq I r t).trans (record_interp_eq_iff (labels I) r t)

end Silmaril.Calculi.SSABridge.Relational.EEC.Proofs
