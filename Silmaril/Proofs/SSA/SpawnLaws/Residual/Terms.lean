module

public import Silmaril.SSA.SpawnLaws.Residual.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Open
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Sequence
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Join
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Actions
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Bounds
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Drain

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {A B : S.Ty} {L : LTyR I Γ l} {P F : Assn I Γ} {φ : Fx}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)

include hE in
theorem all_thread {s : STm I Γ l} (n : LocalThreads s) (v : ValidS L s P) (γ : I.env Γ) :
    I.M.Thread I.TAct (Sched.close (s.den γ)) (P.sat γ) (L.post γ) :=
  ⟨(all_local n γ).mono (fun _ a => a.imp_left GAct.loc), v.close hE γ,
    ⟨_, supports_closed s γ⟩, ⟨_, L.supports_post γ⟩⟩

include hE hI hW progress

theorem agree_seq_terms {a : STm I Γ (.arr A)} {b : STm I (A :: Γ) l} {Q : Assn I (A :: Γ)}
    (na : LocalThreads a) (nb : LocalThreads b) (va : ValidS (.arr A Q φ) a P)
    (vb : ValidS L.wk b Q) (γ : I.env Γ) :
    I.M.Agree (Sched.close ((STm.seq a b).den γ))
      ((Sched.close (a.den γ)).bind fun x => Sched.close (b.den (γ, x))) (P.sat γ) := by
  refine agree_close_seq hE hI hW progress (Q' := L.post γ) (open_thread hE na va γ)
    ?_ (b.funSupports_den γ)
  intro x
  have h := all_thread hE nb vb (γ, x)
  rwa [LTyR.post_wk] at h

theorem agree_par_terms {a : STm I Γ (.arr A)} {b : STm I Γ (.arr B)}
    {k : STm I (B :: A :: Γ) l} {P₁ P₂ : Assn I Γ} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {φ₁ φ₂ : Fx} (na : LocalThreads a) (nb : LocalThreads b) (nk : LocalThreads k)
    (va : ValidS (.arr A Q₁ φ₁) a P₁) (vb : ValidS (.arr B Q₂ φ₂) b P₂)
    (vk : ValidS L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) (γ : I.env Γ) :
    I.M.Agree (Sched.close ((STm.par a b k).den γ))
      ((I.sch.inter (Sched.close (a.den γ)) (Sched.close (b.den γ))).bind
        fun p => Sched.close (k.den ((γ, p.1), p.2))) (((P₁.star P₂).star F).sat γ) := by
  let c := I.sch.joinP (a.den γ) (b.den γ)
  let Q := starPost (parPost 𝔸 ((LTyR.arr A Q₁ φ₁).post γ) ((LTyR.arr B Q₂ φ₂).post γ)) (F.sat γ)
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have inv := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  have tc := Thread.inter I.sch e hW (I.tAct_persAct hW) (.inr rfl)
    (all_thread hE na va γ) (all_thread hE nb vb γ)
  obtain ⟨_, si⟩ := tc.sup
  obtain ⟨_, sp⟩ := tc.supQ
  have sq := supports_starPost sp (F.supports γ)
  rw [← Finset.coe_union] at sq
  have sc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c := fun π hπ => by
    unfold c
    rw [I.sch.smul_joinP, a.supports_den γ π hπ, b.supports_den γ π hπ]
  have scc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Sched.close c) :=
    fun π hπ => by rw [Sched.smul_close, sc π hπ]
  have lc : ∀ π : FinPerm 𝔸, Acts (LocalChoice I) (Sched.close (π • c)) := by
    intro π
    unfold c
    rw [I.sch.smul_joinP, STm.den_smul, STm.den_smul]
    exact acts_join I.sch (.inr rfl) (all_local na _) (all_local nb _)
  have loc := lc 1
  rw [one_smul] at loc
  have openJ : I.M.Thread I.TAct c (((P₁.star P₂).star F).sat γ) (residualPost I Q) := by
    have rs := residual_support hE sq
    refine ⟨(bounds_acts (bounds_close.mp loc)).mono (fun _ h => h.imp_left GAct.loc),
      Safe.triple₀ e rs ?_, ⟨_, sc⟩, ⟨_, rs⟩⟩
    rintro w ⟨_, f, ⟨u, v, hu, hv, j⟩, hf, jf⟩
    exact ⟨_, safe_residual hE lc ((Safe.joinP I.sch monotone_const monotone_const
      (va γ u hu _ Finset.Subset.rfl) (vb γ v hv _ Finset.Subset.rfl) j).frameS hf jf)⟩
  have seq := agree_close_seq hE hI hW progress (Q' := L.post γ) openJ (fun p => by
    have t := all_thread hE nk vk ((γ, p.1), p.2)
    rw [LTyR.post_wk, LTyR.post_wk] at t
    exact ⟨t.acts, fun w hw => t.triple w (par_post_sub γ p hw), t.sup, t.supQ⟩)
    (k.funSupports_den₂ γ)
  have pair := agree_close_join hE hI hW progress (open_thread hE na va γ) (open_thread hE nb vb γ)
    (bounds_acts (bounds_close.mp (all_local na γ))) (bounds_acts (bounds_close.mp (all_local nb γ)))
    (P₂.supports γ)
  have closed := I.sch.agree_inter_seq_left_ghost hE hI hW progress (all_local na γ)
    (all_thread hE nb vb γ).acts (va.close hE γ) (vb.close hE γ) (supports_closed a γ) (supports_closed b γ)
  have sk : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      (fun p : I.ty A × I.ty B => Sched.close (k.den ((γ, p.1), p.2))) :=
    fun π hπ p => by rw [Sched.smul_close, k.funSupports_den₂ γ π hπ p]
  exact seq.trans (Agree.bind e inv si scc sk sk sq (Triple.frame sp (F.supports γ) tc.triple)
    ((closed.trans pair.symm).frame _) (fun _ => Agree.refl _ _)).symm

omit hE hI hW progress in
theorem joinedLoops_of_effect {t : STm I Γ l} (h : maySpawn t = false) : JoinedLoops t := by
  induction t with
  | lift => exact trivial
  | spawn => cases h
  | iter => exact h
  | seq _ _ ia ib | case _ _ _ ia ib =>
    simp only [maySpawn, Bool.or_eq_false_iff] at h
    exact ⟨ia h.1, ib h.2⟩
  | par _ _ _ ia ib ik =>
    simp only [maySpawn, Bool.or_eq_false_iff] at h
    exact ⟨ia h.1.1, ib h.1.2, ik h.2⟩

theorem serial_residual {Sg : Specs I} {𝓔 : EffAlg I}
    (hW2 : NomSepAlg.W2 𝔸 W) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {s : STm I Γ l} (d : DerS Sg 𝓔 L s P) (n : LocalThreads s) (m : JoinedLoops s) : ClosedAgreement s P := by
  have sound : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} {P : Assn I Γ},
      DerS Sg 𝓔 L s P → ValidS L s P := DerS.sound hE hI hW hW2 hSg hAx
  induction d with
  | lift d _ =>
    intro γ
    rw [STm.den, Sched.close_lift]
    exact serial_reg hE hI hW hW2 progress hSg hAx d n.1 γ
  | spawn da db ia ib =>
    exact image_spawn_of hE hI hW progress (all_local n.1) (fun γ => (all_thread hE n.2 (sound db) γ).acts)
      (sound da) (sound db) (ia n.1 m.1) (ib n.2 m.2)
  | seq da db ia ib =>
    exact image_seq_of hE hI hW (agree_seq_terms hE hI hW progress n.1 n.2 (sound da) (sound db))
      (sound da) (ia n.1 m.1) (ib n.2 m.2)
  | par da db dk ia ib ik =>
    exact image_par_of hE hI hW progress
      (agree_par_terms hE hI hW progress n.1 n.2.1 n.2.2 (sound da) (sound db) (sound dk))
      (all_local n.1) (fun γ => (all_thread hE n.2.1 (sound db) γ).acts)
      (sound da) (sound db) (ia n.1 m.1) (ib n.2.1 m.2.1) (ik n.2.2 m.2.2)
  | @case _ _ _ _ _ _ v _ _ _ _ ia ib =>
    intro γ w hw
    simp only [STm.den, serialS, RTm.den]
    cases hv : I.val v γ with
    | inl x => exact ia n.1 m.1 (γ, x) w ⟨hw, hv⟩
    | inr y => exact ib n.2 m.2 (γ, y) w ⟨hw, hv⟩
  | iter da ia =>
    refine image_iter_of hE hI hW _ ?_ (sound da) (ia n (joinedLoops_of_effect m))
    intro γ
    rw [close_iter_lift _ m γ]
    exact Agree.refl _ _
  | conseq _ hp ih => exact fun γ => (ih n m γ).mono (hp γ)
  | narrow _ _ ih => exact ih n m
  | frame _ F ih => exact fun γ => (ih n m γ).frame (F.sat γ)
  | or _ _ ih ih' => exact fun γ w hw => hw.elim (ih n m γ w) (ih' n m γ w)
  | bot => exact fun _ _ hw => hw.elim

end Silmaril.SSA.SpawnLaws.Proofs
