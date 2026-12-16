module

public import Silmaril.Proofs.SSA.ThreadLaws.Commute.Exchange
public import Silmaril.SSA.ThreadLaws.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSemRen.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms

/-! Pool proof of Neel Krishnaswami's *SSA v2*, §4.12. The weakening of the
obligation on return follows his `CDer.forkBoth` in `lean/SSA/Conc/MetaDerived.lean`
at `80df7eaef18731316a51ccf036a32b6eb662b033`. -/

public section

namespace SSA.Ref.ThreadLaws.Commute

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {A B : S.Ty}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {P Q : FmlIn T Γ} {D : CAssn T Γ} {U : CAssn T (A :: Γ)}
  {c : CTm T Γ (.arr .unit) .reg} {d : CTm T Γ (.arr A) .reg}
  {r : CTm T (A :: Γ) l .reg} {εc εd : 𝓔.E Γ} {εr : 𝓔.E (A :: Γ)} {φ ψ : Fx}

open Silmaril.SSA.ThreadLaws Silmaril.SSA.ThreadLaws.Commute

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW hL in
private theorem valid_wk {k : CTm T Γ l .reg} (hk : CValidReg L k D) (B : S.Ty) :
    CValidReg (L.wk (A := B)) k.wk D.wk := by
  have hr := (CEqReg.refl (E := EqSem.pool T hE hI hW hL) hE hW hk).ren (Ren.wk (A := B))
  rw [← LTyR.wk_eq_ren, ← Assn.wk_eq_ren] at hr
  exact hr.left

include hW in
private theorem valid_frame_left (hd : CValidReg (.arr A U ψ) d D) (F : CAssn T Γ) :
    CValidReg (.arr A (F.wk.star U) ψ) d (F.star D) := by
  rw [Std.star_comm F.wk, Std.star_comm F]
  exact hd.frame hW F

include hW in
private theorem valid_fork (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidReg (.arr .unit Q.wk.assn φ) c P.assn)
    {k : CTm T (.base T.tid :: Γ) l .reg}
    (hk : CValidReg L.wk k ((handle (.var .z) Q.wk).star D.wk)) :
    CValidReg L (.fork P Q c k) (P.assn.star D) := by
  have ht := valid_frame_left hW hc (obsA T Γ Q.lv ∅)
  refine CValidReg.fork hW (φ := φ) hP (ht.narrow ?_) hk
  intro γ x
  have hs : (obsA T (.unit :: Γ) Q.lv ∅).Entails (obsAny T (.unit :: Γ)) :=
    fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩
  exact Std.star_mono hs (Std.entails_refl Q.wk.assn) (γ, x)

include hE hI hW hL in
private theorem valid_unit_seq (hc : CValidReg (.arr .unit Q.wk.assn φ) c P.assn)
    {k : CTm T Γ l .reg} (hk : CValidReg L k (Q.assn.star D)) :
    CValidReg L (.slet (.lam k.wk) c) (P.assn.star D) :=
  .slet hE hW (.lam φ (valid_wk hE hI hW hL hk .unit)) (hc.frame hW D)

include hE hI hW hL in
private theorem valid_early (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidReg (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidReg (.arr A U ψ) d D) (hr : CValidReg L.wk r (Q.wk.assn.star U)) :
    CValidReg L (early P Q c d r) (P.assn.star D) := by
  let E := EqSem.pool T hE hI hW hL
  have hr' := ((CEqReg.refl (E := E) hE hW hr).ren (Ren.wk (A := .base T.tid)).lift).left
  rw [across_star, lift_stoup] at hr'
  have hj := CValidReg.join hW (v := .var (.s .z)) (Q := Q.wk.wk) hr'
  rw [← Std.handle_wk (A := A) .z Q.wk] at hj
  exact valid_fork hW hP hc (.slet hE hW (.lam ψ hj)
    (valid_frame_left hW (valid_wk hE hI hW hL hd (.base T.tid)) (handle (.var .z) Q.wk)))

include hE hI hW hL in
theorem valid_left (hc : CValidReg (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidReg (.arr A U ψ) d D) (hr : CValidReg L.wk r (Q.wk.assn.star U)) :
    CValidReg L (left c d r) (P.assn.star D) :=
  valid_unit_seq hE hI hW hL hc (.slet hE hW (.lam ψ hr) (valid_frame_left hW hd Q.assn))

/-- Only the child needs total validity for this step. -/
theorem first (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidRegT (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidReg (.arr A U ψ) d D)
    (hr : CValidReg L.wk r (Q.wk.assn.star U)) (hlc : c.Local) :
    CEqReg (EqSem.pool T hE hI hW hL) L (early P Q c d r) (left c d r) (P.assn.star D) := by
  have hleft := valid_left hE hI hW hL hc.forget hd hr
  have hearly := valid_early hE hI hW hL hP hc.forget hd hr
  have hchild := hc.frame hW (obsA T Γ Q.lv ∅)
  rw [Std.star_comm P.assn] at hchild
  exact (ceqReg_pool_iff hE hI hW hL).2 ⟨hearly, hleft,
    forkFirst hE hI hW hL P Q d r hlc hchild hearly hleft⟩

/-- Neither region needs total validity for the join under the binder. -/
theorem finish (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidReg (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidReg (.arr A U ψ) d D)
    (hr : CValidReg L.wk r (Q.wk.assn.star U)) :
    CEqReg (EqSem.pool T hE hI hW hL) L (late P Q c d r) (right c d r) (P.assn.star D) := by
  have hw : CValidReg (.arr .unit Q.wk.wk.assn φ) (c.wk (A := A)) P.wk.assn :=
    valid_wk hE hI hW hL hc A
  have hser := valid_unit_seq hE hI hW hL (P := P.wk) (Q := Q.wk) hw hr
  have hpar : CValidReg L.wk (.fork P.wk Q.wk c.wk (.join (.var .z) r.wk))
      (P.wk.assn.star U) :=
    valid_fork (P := P.wk) (Q := Q.wk) hW (fun γ => hP γ.1) hw
      (.join hW (valid_wk hE hI hW hL hr (.base T.tid)))
  have hjoin := (ceqReg_pool_iff hE hI hW hL).2 ⟨hpar, hser,
    forkJoinAt_of_equivariant hE hW P.wk Q.wk c.wk r hpar hser⟩
  exact CEqReg.seq hE hW (valid_frame_left hW hd P.assn) (fun _ => rfl) (fun _ => rfl) hjoin

/-- Only the parent prefix needs total validity for this step. -/
theorem past (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidReg (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidRegT (.arr A U ψ) d D)
    (hr : CValidReg L.wk r (Q.wk.assn.star U)) (hld : d.Local) :
    CEqReg (EqSem.pool T hE hI hW hL) L (early P Q c d r) (late P Q c d r) (P.assn.star D) := by
  have hearly := valid_early hE hI hW hL hP hc hd.forget hr
  have hlate := (finish hE hI hW hL hP hc hd.forget hr).left
  have hpast := forkPast (L := L) hE hI hW hL P Q c
    (.join (.var (.s .z)) (r.ren Ren.wk.lift)) hld hd hearly
  rw [join_swap] at hpast
  exact (ceqReg_pool_iff hE hI hW hL).2 ⟨hearly, hlate, hpast hlate⟩

theorem pools (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidRegT (.arr .unit Q.wk.assn φ) c P.assn)
    (hd : CValidRegT (.arr A U ψ) d D)
    (hr : CValidReg L.wk r (Q.wk.assn.star U)) (hlc : c.Local) (hld : d.Local) :
    CEqReg (EqSem.pool T hE hI hW hL) L (left c d r) (right c d r) (P.assn.star D) :=
  (first hE hI hW hL hP hc hd.forget hr hlc).symm.trans
    ((past hE hI hW hL hP hc.forget hd hr hld).trans
      (finish hE hI hW hL hP hc.forget hd.forget hr))

end SSA.Ref.ThreadLaws.Commute
