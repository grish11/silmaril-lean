module

public import Silmaril.SSA.FixIgnores.Defs

@[expose] public section

namespace Silmaril.SSA.FixIgnores.Proofs

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}

theorem precise_iff (Q : Assn I Γ) :
    Precise Q ↔ ∀ γ (p q u v w : W), p ∈ Q.sat γ → q ∈ Q.sat γ →
      Join u p w → Join v q w → p = q := by
  constructor
  · intro hd γ p q u v w hp hq a b
    have eq := (hd γ (a₁ := .unit) (a₂ := .unit) a b hp hq).2
    subst v
    exact join_cancel (join_comm a) (join_comm b)
  · intro he γ w u p v q x y a b hp hq
    have eq := he γ p q u v w hp hq a b
    subst q
    exact ⟨by cases x; cases y; rfl, join_cancel a b⟩

theorem den_hv' (Q : Assn I (A :: Γ)) (t : RTm I Γ l (.lab (.arr A))) (γ : I.env Γ) (x : I.ty A) :
    (hv Q t).den γ x =
      Tree.bind (I.havocT ((Q.wk (A := .unit)).fam (γ, x))) (fun _ => t.den γ x) := by
  unfold hv
  change (RTm.havoc Q (.app t.wk (.var .z))).den (γ, x) = _
  rw [RTm.den_havoc]
  congr 1
  funext _
  exact congrFun (RTm.den_lam_eta t γ) x

theorem den_hv (Q : Assn I (A :: Γ)) (t : RTm I Γ l (.lab (.arr A))) (γ : I.env Γ) (x : I.ty A) :
    (hv Q t).den γ x = Tree.bind ((entry Q).den γ x) (t.den γ) := by
  rw [den_hv', entry, den_hv', Tree.bind_assoc]
  congr 1
  funext _
  exact (Tree.ret_bind x (t.den γ)).symm

theorem den_onBack (Q : Assn I (A :: Γ)) (t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A)))
    (γ : I.env Γ) :
    (onBack Q t).den γ = fun x => Tree.bind (t.den γ x) (Machine.hat ((entry Q).den γ)) := by
  unfold onBack
  rw [RTm.den_ssubst]
  funext x
  change Tree.bind (t.den γ x) _ = _
  congr 1
  funext z
  cases z with
  | inl y => rfl
  | inr a => exact den_hv Q (.snd .stoup) γ a

variable {m : Mode} {ε : Fx} {L : LTyR I Γ l}

theorem reg_wk {r : RTm I Γ l .reg} {P : Assn I Γ} (hr : ValidReg m L r P ε) :
    ValidReg m (L.wk (A := A)) r.wk P.wk ε := by
  rintro ⟨γ, a⟩
  rw [RTm.den_wk, LTyR.post_wk, LTyR.fx_wk, supp_cons]
  exact (hr γ).monoD Finset.subset_union_left

theorem swap {P Q : Assn I Γ} : (P.star Q).Entails (Q.star P) :=
  fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨q, p, hq, hp, join_comm j⟩

theorem room (Q : Assn I Γ) : Assn.Room Q (Q.wk (A := .unit)) :=
  fun _ p h _ w j => ⟨.unit, p, h, w, j⟩

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
include hE hI hW1 hW2

theorem valid_havoc {P Q : Assn I Γ} {r : RTm I Γ l .reg} (hd : Precise Q)
    (hr : ValidReg m L r (P.star Q) ε) : ValidReg m L (RTm.havoc Q r) (P.star Q) Fx.none := by
  have hc : ValidReg m (L.wk (A := .unit) |>.wk (A := .unit)) r.wk.wk
      (Q.wk.wk.star P.wk.wk) ε := reg_wk (reg_wk (hr.conseq swap))
  cases m with
  | part =>
    have hu := ValidReg.inhale hE hI hW1 (F := P.wk) hc
    have hv := ValidReg.exhale hE hI hW1 (F := P) .unit hd (hu.conseq (fun _ _ h => h.1))
    exact (hv.conseq swap).subEffect (Fx.le_none _)
  | tot =>
    have hv := ValidReg.refillTotal hE hI hW1 hW2 (F := P) .unit hd (room Q.wk)
      (hc.conseq (fun _ _ h => h.1))
    exact (hv.conseq swap).subEffect (Fx.le_none _)

theorem valid_hv {P Q : Assn I (A :: Γ)} {t : RTm I Γ l (.lab (.arr A))} (hd : Precise Q)
    (ht : ValidLab m L t (.arr A (P.star Q) ε)) :
    ValidLab m L (hv Q t) (.arr A (P.star Q) Fx.none) := by
  apply ValidLab.lam
  apply valid_havoc hE hI hW1 hW2 hd (ε := ε)
  rintro ⟨γ, a⟩
  rw [LTyR.post_wk, LTyR.fx_wk, supp_cons]
  have eq := congrFun (RTm.den_lam_eta t γ) a
  change (RTm.app t.wk (.var .z)).den (γ, a) = t.den γ a at eq
  rw [eq]
  exact ht γ a

end Silmaril.SSA.FixIgnores.Proofs
