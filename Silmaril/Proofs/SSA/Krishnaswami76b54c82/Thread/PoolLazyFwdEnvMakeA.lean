module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms
import all Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackInvEnv

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvMakeA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V6807f849.SC.Pool (Lbl.TouchesLk)
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LbThr LibSt LibSt.supports_iff tk_emp)
open _root_.SSA.V292a0645.SC.Pool (Lbl.ent)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.supports_iff lib_part_supports supp_fst_subset_part tkn
  tkn_subset_of_join)
open _root_.SSA.V35c1ddb8.SC.Pool (cells_at tkn_subset_of_supports)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (Lbl.takes hdls_at tkn_join tkn_subset_supp)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv LzSt.shown_cell)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Veacde6ef.SC.Pool (supp_lk_part supp_th_part)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {own : W → Finset 𝔸} {G : Finset 𝔸}

theorem proof_fmk_supports_noFree {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {o : LibSt 𝔸 S W Fml Y Q} (h : Supports (↑s : Set 𝔸) o) :
    Supports (↑s : Set 𝔸) (⟨o.pool, o.prod, o.env, ∅, o.priv⟩ : LibSt 𝔸 S W Fml Y Q) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := LibSt.supports_iff.1 h
  exact LibSt.supports_iff.2 ⟨h1, h2, h3, Finset.empty_subset _, h5⟩

theorem proof_fmk_core (H : BackHyp M sem E own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hl : LRel NoRes l l₀)
    (hm : (Env.liberal M sem E F).move y.env B N l₀ acc x₁.env)
    (hok : MvOk sem ((Env.liberal M sem E F).part y.env) l₀
      ((Env.liberal M sem E F).part x₁.env))
    (hprod : BigJoin (y.pool.part ((Env.liberal M sem E F).part x₁.env)) y.pool.slots
      x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (hlib : BigJoin (x₁.env.pool.part (E.part x₁.env.env)) x₁.env.pool.slots x₁.env.prod)
    (hfree : x₁.env.free ⊆ y.env.free)
    (hpriv : x₁.env.priv = y.env.priv ∨
      (l₀ = .quiet ∧ x₁.env.priv ⊆ y.env.priv ∪ B ∪ y.env.free))
    (hthr : x₁.env.pool.pool.dom ⊆ y.env.pool.pool.dom ∪ B ∪ y.env.free)
    (hids : x₁.env.pool.pool.dom ∪ x₁.env.pool.out.dom ⊆
      y.env.pool.pool.dom ∪ y.env.pool.out.dom ∪ B ∪ y.env.free)
    (htbl : x₁.env.pool.lk.dom ∪ x₁.env.pool.th.dom ⊆
      y.env.pool.lk.dom ∪ y.env.pool.th.dom ∪ B ∪ y.env.free)
    (hsup : ∀ s : Finset 𝔸, Supports (↑s : Set 𝔸) y.env.pool → Supports (↑s : Set 𝔸) y.env.env →
      ∃ Bf : Finset 𝔸, Bf ⊆ B ∪ y.env.free ∧ Disjoint Bf x₁.env.free ∧
        Supports (↑(s ∪ G ∪ Bf ∪ l₀.given) : Set 𝔸) x₁.env.pool ∧
        Supports (↑(s ∪ G ∪ Bf ∪ l₀.given) : Set 𝔸) x₁.env.env ∧
        l₀.names ⊆ s ∪ G ∪ Bf ∪ l₀.given)
    (hmade : l₀.made ⊆ B)
    (hold : y.env.pool.lk.dom ∪ y.env.pool.th.dom ⊆ y.env.priv ∧
        Disjoint y.env.pool.pool.dom y.env.pool.out.dom →
      x₁.env.pool.lk.dom ∪ x₁.env.pool.th.dom ⊆ x₁.env.priv ∧
        Disjoint x₁.env.pool.pool.dom x₁.env.pool.out.dom)
    (htf : Disjoint (tkn y.prod) y.env.free) (hpf : Disjoint gh.Pc y.env.free)
    (hseenF : y.env.free ⊆ y.seen) (hwF : Disjoint y.env.free y.wait)
    (hkf : Disjoint (σ.pool.dom ∪ σ.tok.dom ∪ σ.lk.dom ∪ σ.th.dom) y.env.free)
    (hthrF : ∀ s c p, σ.pool.val s = some (c, p) → Disjoint (tkn p) y.env.free)
    (hlkF : ∀ ℓ R e, σ.lk.val ℓ = some (R, e) → Disjoint (tkn e.part) y.env.free)
    (hthF : ∀ a Q e, σ.th.val a = some (Q, e) → Disjoint (tkn e.part) y.env.free) :
    BackInv sem own G gh D σ (SSA.Vc314fd3e.SC.Pool.LzSt.noFree y) ((Env.liberal M sem E F).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty →
    g.2 = (shown y).2 → g₁.2 = (shown x₁).2 →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁)
      ((Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) := by
  intro hI hσD hyD hfit hlw hlw' hmv hB hout hout₁ hg hg₁
  obtain ⟨p1, pr1, e1, w1, pv1, b1, sn1, pk1⟩ := x₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hkeep
  dsimp only at hm hok hprod hlib hfree hpriv hthr hids htbl hsup hlw' hg₁ hold
  show BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁
    ⟨y.pool, pr1, ⟨e1.pool, e1.prod, e1.env, ∅, e1.priv⟩, y.wait, y.priv, y.bound,
      y.seen ∪ B ∪ l.names, y.park⟩ ((Env.liberal M sem E F).part e1) (E.part e1.env)
  have hOld := hold hI.libOld
  clear hold
  obtain ⟨hyP, hyPr, hyE, hyW, hyPv, -, hySn, hyPk⟩ := LzSt.supports_iff.1 hyD
  obtain ⟨hoP, hoPr, hoE, hoF, hoPv⟩ := LibSt.supports_iff.1 hyE
  have hBD : Disjoint B D := (Finset.disjoint_union_right.1 hB).1

  have hm' : (Env.liberal M sem E fun _ => True).move y.env B N l₀ acc e1 :=
    hm.imp (fun h => ⟨h.1, fun _ => trivial⟩) id
  have hN : (Env.liberal M sem E fun _ => True).Named G :=
    Env.Named.liberal H.w1 H.pers H.equiv H.noInv H.semEq H.named (fun _ _ _ h => h)
  have hGD : G ⊆ D := hI.seenG.trans (LzSt.supports_iff.1 hyD).2.2.2.2.2.2.1
  have hBN : B ⊆ N := hN.known _ _ _ _ _ _ hm'
  have hgiv : l₀.given = l.given ∧ l₀.names = l.names := by
    cases hl with
    | quiet => exact ⟨rfl, rfl⟩
    | node lb => exact ⟨rfl, rfl⟩
    | cont t p o hx => exact hx.elim
  have hgD : l.given ⊆ D := hmv.given_subset hσD
  obtain ⟨sc, hsc, hscd⟩ := hI.conf
  obtain ⟨sf0, hGsf0, hsfx0, hsfseen0, hsfw0⟩ := hI.libFix

  set sf : Finset 𝔸 := sf0 ∪ y.env.free with hsf
  have hGsf : G ⊆ sf := hGsf0.trans Finset.subset_union_left
  have hsfx : Supports (↑sf : Set 𝔸) y.env := by
    obtain ⟨h1, h2, h3, -, h5⟩ := LibSt.supports_iff.1 hsfx0
    have hs : (↑sf0 : Set 𝔸) ⊆ ↑sf := Finset.coe_subset.2 Finset.subset_union_left
    exact LibSt.supports_iff.2 ⟨h1.mono hs, h2.mono hs, h3.mono hs, Finset.subset_union_right,
      h5.trans Finset.subset_union_left⟩
  have hsfseen : sf ⊆ y.seen := Finset.union_subset hsfseen0 hseenF
  have hsfw : Disjoint sf y.wait := Finset.disjoint_union_left.2 ⟨hsfw0, hwF⟩
  have hfreeW : Disjoint y.env.free y.wait := hwF
  obtain ⟨sL, hsLp, hsLe, hsLd⟩ := hI.libConf
  obtain ⟨Bf, hBf, hBfd, hsp1, hse1, hnm1⟩ := hsup sL hsLp hsLe
  have hwD : y.wait ⊆ D := hyW
  have hBw : Disjoint B y.wait := hBD.mono_right hwD
  have hBfree : Disjoint B y.env.free := hBD.mono_right hoF
  have hkPool : Disjoint σ.pool.dom y.env.free := hkf.mono_left
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hkTok : Disjoint σ.tok.dom y.env.free := hkf.mono_left
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hkLk : Disjoint σ.lk.dom y.env.free := hkf.mono_left
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have hkTh : Disjoint σ.th.dom y.env.free := hkf.mono_left Finset.subset_union_right
  have hmc := move_cases hl hmv
  have hIprod : BigJoin (y.pool.part ((Env.liberal M sem E F).part y.env)) y.pool.slots y.prod :=
    hI.prodOk
  obtain ⟨R, hR, hR'⟩ := bj_env_split hIprod hprod
  have hσpt : σ₁.pool = σ.pool ∧ σ₁.tok = σ.tok := by
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -⟩ <;> exact ⟨rfl, rfl⟩
  have hσdom : σ₁.lk.dom ∪ σ₁.th.dom ⊆ σ.lk.dom ∪ σ.th.dom ∪ B := by
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, rfl, hact⟩
    · exact Finset.subset_union_left
    · refine (TblStep.dom_sub (EAct.tblStep hact)).trans ?_
      exact Finset.union_subset_union (subset_refl _) hmade
  obtain ⟨hσlk, hσth, hσpl, hσtk, -⟩ := cfg_dom_sub hσD
  have hscw : Disjoint sc y.wait := hscd.mono_right Finset.subset_union_left
  have hgn : l.given ⊆ l.names := MvLbl.given_subset_names l
  obtain ⟨hlib1, -⟩ := hN.made sf y.env B N l₀ acc e1 hGsf hsfx hm'
  rw [hgiv.1] at hlib1
  have hlib1d : Disjoint (sf ∪ B ∪ l.given) y.wait :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hsfw, hBw⟩,
      hlw.mono_left hgn⟩
  have hlib1s : sf ∪ B ∪ l.given ⊆ y.seen ∪ B ∪ l.names :=
    Finset.union_subset_union (Finset.union_subset_union hsfseen (subset_refl _)) hgn
  have hseenE : Supports (↑(y.seen ∪ B ∪ l.names) : Set 𝔸) e1 :=
    hlib1.mono (Finset.coe_subset.2 hlib1s)
  have hgL : tkn ((Env.liberal M sem E F).part e1) ⊆
      tkn ((Env.liberal M sem E F).part y.env) ∪ l.names := by
    rcases hmc with ⟨-, rfl, rfl, -⟩ | ⟨lb, T', -, rfl, rfl, -⟩
    · have e : ((Env.liberal M sem E F).part e1).2 =
          ((Env.liberal M sem E F).part y.env).2 := hok
      show tkn _ ⊆ tkn _ ∪ (∅ : Finset 𝔸)
      rw [Finset.union_empty]
      unfold tkn
      rw [e]
    · obtain ⟨T₀, T₀', hact⟩ := hok
      exact (EAct.tkn_sub hact)
  have hTS : tkn pr1 ⊆ tkn y.prod ∪ l.names := by
    rw [tkn_join hR', tkn_join hR]
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · have := hgL ha
      simp only [Finset.mem_union] at this
      tauto
    · tauto
  have hgT : tkn g ⊆ tkn y.prod := by
    have : tkn g = tkn (shown y) := by unfold tkn; rw [hg]
    rw [this]; exact tkn_shown_sub y
  have hprodD : tkn y.prod ⊆ D := tkn_subset_of_supports hyPr
  have hprivSub : e1.priv ⊆ y.env.priv ∪ B ∪ y.env.free := by
    rcases hpriv with h | ⟨-, h⟩
    · rw [h]; exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact h
  have hdisjPriv : ∀ A : Finset 𝔸, Disjoint A y.env.priv → A ⊆ D → Disjoint A y.env.free →
      Disjoint A e1.priv := fun A h1 h2 h3 => Finset.disjoint_left.2 fun a ha ha' => by
    have h := hprivSub ha'
    simp only [Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact Finset.disjoint_left.1 h1 ha h
    · exact Finset.disjoint_left.1 hBD h (h2 ha)
    · exact Finset.disjoint_left.1 h3 ha h
  have hprodPriv : Disjoint (tkn y.prod) (gh.Pc ∪ e1.priv) := by
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    rcases Finset.mem_union.1 ha' with h | h
    · exact Finset.disjoint_left.1 hI.tsEnv ha (Finset.mem_union_left _ h)
    · have h' := hprivSub h
      simp only [Finset.mem_union] at h'
      rcases h' with (h' | h') | h'
      · exact Finset.disjoint_left.1 hI.tsEnv ha (Finset.mem_union_right _ h')
      · exact Finset.disjoint_left.1 hBD h' (hprodD ha)
      · exact Finset.disjoint_left.1 htf ha h'
  have hnodePriv : ∀ lb : SSA.Pool.Lbl 𝔸 W Fml, l₀ = .node lb → e1.priv = y.env.priv := fun lb h => by
    rcases hpriv with hp | ⟨hq, -⟩
    · exact hp
    · rw [h] at hq; cases hq
  have hIpark : ∃ r₀ : Part 𝔸 W Fml, Join r₀ y.park y.pool.rest := hI.parkRest
  obtain ⟨dk, hdk⟩ := park_apart (x := y) hIpark hIprod
  have hparkCell : ∀ ℓ ∈ y.park.2.2.1.dom,
      ((Env.liberal M sem E F).part y.env).2.2.1.val ℓ = none := fun ℓ hℓ => by
    obtain ⟨R', hR'⟩ : ∃ R, y.park.2.2.1.val ℓ = some (LCell.full true R) := hI.parkLk ℓ hℓ
    have := cells_at hdk ℓ
    rw [hR'] at this
    exact ojoin_full_none this
  have hparkHdl : ∀ a ∈ y.park.2.1.dom,
      ((Env.liberal M sem E F).part y.env).2.1.val a = none := fun a ha =>
    ojoin_excl_none (hdls_at hdk a) (FMap.mem_dom_iff.1 ha |>.elim fun _ h => by simp [h])
  have hparkRun : ∀ a ∈ y.park.2.2.2.dom,
      ((Env.liberal M sem E F).part y.env).2.2.2.val a = none := fun a ha =>
    ojoin_excl_none (runs_at hdk a) (FMap.mem_dom_iff.1 ha |>.elim fun _ h => by simp [h])
  have hcopy : ∀ ℓ R' r, y.pool.lk.val ℓ = some (R', .free r) → ℓ ∉ y.priv → ∀ p₀ cl,
      cl.held = true → Join p₀ (cell W ℓ cl) ((Env.liberal M sem E F).part y.env) →
      False := fun ℓ R' r h1 h2 p₀ cl hh hj => by
    obtain ⟨cl', hcl', hnh⟩ : ∃ cl : LCell Fml, y.prod.2.2.1.val ℓ = some cl ∧ cl.held = false :=
      hI.cpFree ℓ R' r h1 h2
    have hgl : ohd (((Env.liberal M sem E F).part y.env).2.2.1.val ℓ) = true := by
      rw [(ojoin_hd (cells_at hj ℓ)).1]; simp [cell, ohd, hh]
    have e1' := (ojoin_hd (cells_at hR ℓ)).1
    rw [hcl', hgl, Bool.true_or] at e1'
    simp [ohd, hnh] at e1'
  have hentPc : ∀ lb : SSA.Pool.Lbl 𝔸 W Fml, l₀ = .node lb → lb.made = ∅ → (Lbl.ent lb) ∉ gh.Pc :=
    fun lb h hm0 hP => by
      rw [h] at hok
      obtain ⟨T₀, T₀', hact⟩ := hok
      have := tkn_subset_of_join hR (EntTok.mem (EAct.entTok hact) hm0)
      exact Finset.disjoint_left.1 hI.tsEnv this (Finset.mem_union_left _ hP)
  have htkNH : ∀ (lb : SSA.Pool.Lbl 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), EAct sem σ.toTbl g lb T' g₁ →
      ∀ ℓ, ohd (g.2.2.1.val ℓ) = true → ohd ((Lbl.takes lb).2.2.1.val ℓ) = false := by
    intro lb T' hact ℓ hgℓ
    have hts := (EAct.tblStep hact)
    have key : ∀ (i : Slot 𝔸) (r : Part 𝔸 W Fml), i ∈ σ.slots → i ≠ Slot.env →
        σ.part g i = r → ohd (r.2.2.1.val ℓ) = false := by
      intro i r hi hie hr
      obtain ⟨c, -, hc, -⟩ := bj_pair hfit.prod Cfg.env_mem_slots hi (Ne.symm hie)
      rw [hr] at hc
      have := ojoin_hd (cells_at hc ℓ)
      cases h : ohd (r.2.2.1.val ℓ)
      · rfl
      · exact (this.2 ⟨hgℓ, h⟩).elim
    cases lb with
    | join a pq =>
      obtain ⟨Q, hQ, -⟩ := hts
      exact key (.ent a) pq (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hQ)) (by simp)
        (by simp [Cfg.part, hQ, ThrE.part])
    | acquire ℓ' r =>
      obtain ⟨R', hR', -⟩ := hts
      exact key (.lock ℓ') r (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hR')) (by simp)
        (by simp [Cfg.part, hR', LockE.part])
    | destroy ℓ' r =>
      obtain ⟨R', hR', -⟩ := hts
      exact key (.lock ℓ') r (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hR')) (by simp)
        (by simp [Cfg.part, hR', LockE.part])
    | fork => rfl
    | stop => rfl
    | detach => rfl
    | newlock => rfl
    | release => rfl
  have hsubE : ∀ r : Part 𝔸 W Fml, Sub r g → Disjoint (tkn r) (gh.Pc ∪ y.env.priv) :=
    fun r ⟨x, hx⟩ => hI.tsEnv.mono_left ((tkn_right hx).trans hgT)
  have hpcPriv : ∀ A : Finset 𝔸, Disjoint A (gh.Pc ∪ y.env.priv) → A ⊆ D →
      Disjoint A y.env.free →
      Disjoint A (gh.Pc ∪ e1.priv) := fun A h1 h2 h3 =>
    Finset.disjoint_union_right.2 ⟨h1.mono_right Finset.subset_union_left,
      hdisjPriv A (h1.mono_right Finset.subset_union_right) h2 h3⟩
  refine
    { prodOk := ?prodOk, libProd := ?libProd, libFix := ?libFix, libThr := ?libThr, ownWait := ?ownWait,
      tkWait := ?tkWait, privWait := ?privWait, seenPool := ?seenPool,
      seenProd := ?seenProd, seenWait := ?seenWait, seenPriv := ?seenPriv,
      conf := ?conf, libConf := ?libConf, noOwn := ?noOwn, parkHeap := ?parkHeap, cpLk := ?cpLk,
      cpFree := ?cpFree, deadLk := ?deadLk, cpTh := ?cpTh, deadTh := ?deadTh, deadThr := ?deadThr,
      privApart := ?privApart, libPrivApart := ?libPrivApart, pcFree := ?pcFree, pcD := ?pcD,
      pcApart := ?pcApart, tokOut := ?tokOut, tsLkOut := ?tsLkOut, tsThOut := ?tsThOut, tsOld := ?tsOld,
      tsEnv := ?tsEnv, privThr := ?privThr, parkRest := ?parkRest, parkLk := ?parkLk,
      parkPriv := ?parkPriv, bdWait := ?bdWait, tsLkOld := ?tsLkOld, tsThOld := ?tsThOld,
      shWait := ?shWait, cpRun := ?cpRun, deadRun := ?deadRun, tkFree := ?tkFree, gFree := ?gFree,
      restThr := ?restThr, libTok := ?libTok, libPrivThr := ?libPrivThr, libOld := ?libOld }
  case prodOk => exact hprod
  case libProd => exact hlib
  case libFix =>
    exact ⟨sf ∪ B ∪ l.given, hGsf.trans (Finset.subset_union_left.trans Finset.subset_union_left),
      proof_fmk_supports_noFree hlib1, hlib1s, hlib1d⟩
  case libThr =>
    rw [hσpt.1]
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    have h := hthr ha
    simp only [Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact Finset.disjoint_left.1 hI.libThr h ha'
    · exact Finset.disjoint_left.1 hBD h (hσpl ha')
    · exact Finset.disjoint_left.1 hkPool ha' h
  case ownWait => exact hI.ownWait
  case tkWait =>
    exact Finset.disjoint_left.2 fun a ha haw => by
      rcases Finset.mem_union.1 (hTS ha) with h | h
      · exact Finset.disjoint_left.1 hI.tkWait h haw
      · exact Finset.disjoint_left.1 hlw h haw
  case privWait => exact hI.privWait
  case seenPool =>
    exact hI.seenPool.mono (Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_left))
  case seenProd =>
    have h1 : Supports (↑(y.seen ∪ B ∪ l.names) : Set 𝔸) y.pool :=
      hI.seenPool.mono (Finset.coe_subset.2
        (Finset.subset_union_left.trans Finset.subset_union_left))
    exact Cfg.supports_prod h1 (lib_part_supports hseenE) hprod
  case seenWait =>
    exact hI.seenWait.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  case seenPriv =>
    exact hI.seenPriv.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  case conf =>
    refine ⟨sc ∪ l.names, hmv.supports (hsc.mono (Finset.coe_subset.2 Finset.subset_union_left))
      Finset.subset_union_right, ?_⟩
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hscw,
      Finset.disjoint_empty_right _⟩, Finset.disjoint_union_right.2 ⟨hlw,
      Finset.disjoint_empty_right _⟩⟩
  case libConf =>
    rw [hgiv.1] at hsp1 hse1
    refine ⟨sL ∪ G ∪ Bf ∪ l.given, hsp1, hse1, ?_⟩
    have hGw : Disjoint G y.wait := hsfw.mono_left hGsf
    have hsLw : Disjoint sL y.wait := hsLd.mono_right Finset.subset_union_left
    refine Finset.disjoint_union_right.2 ⟨?_, Finset.disjoint_empty_right _⟩
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hsLw, hGw⟩, ?_⟩, hlw.mono_left hgn⟩
    exact (Finset.disjoint_union_left.2 ⟨hBw, hfreeW⟩).mono_left hBf
  case noOwn =>
    refine Finset.disjoint_left.2 fun a ha haw => ?_
    rcases Finset.mem_union.1 (H.ownJoin _ _ _ hR'.1 ha) with h | h
    · have h1 := H.ownSupp _ h
      have h2 := supp_fst_subset_part (lib_part_supports hlib1) h1
      exact Finset.disjoint_left.1 hlib1d h2 haw
    · exact Finset.disjoint_left.1 hI.noOwn (H.ownSub _ _ _ (join_comm hR.1) h) haw
  case parkHeap => exact hI.parkHeap
  case deadThr => rw [hσpt.1]; exact hI.deadThr
  case privApart =>
    refine (Finset.disjoint_left.2 fun a ha ha' => ?_)
    rcases Finset.mem_union.1 (hσdom ha') with h | h
    · exact Finset.disjoint_left.1 hI.privApart ha h
    · exact Finset.disjoint_left.1 hBD h (hyPv ha)
  case libPrivApart =>
    rcases hpriv with hp | ⟨hq, hp⟩
    · rw [hp]
      refine (Finset.disjoint_left.2 fun a ha ha' => ?_)
      rcases Finset.mem_union.1 (hσdom ha') with h | h
      · exact Finset.disjoint_left.1 hI.libPrivApart ha h
      · exact Finset.disjoint_left.1 hBD h (hoPv ha)
    · have hσe : σ₁ = σ := by
        rcases hmc with ⟨h, -⟩ | ⟨lb, T', -, -, h, -⟩
        · exact h
        · rw [hq] at h; cases h
      rw [hσe]
      refine (Finset.disjoint_left.2 fun a ha ha' => ?_)
      have h := hp ha
      simp only [Finset.mem_union] at h ha'
      rcases h with (h | h) | h
      · exact Finset.disjoint_left.1 hI.libPrivApart h (by simp only [Finset.mem_union]; exact ha')
      · rcases ha' with h' | h'
        · exact Finset.disjoint_left.1 hBD h (hσlk h')
        · exact Finset.disjoint_left.1 hBD h (hσth h')
      · rcases ha' with h' | h'
        · exact Finset.disjoint_left.1 hkLk h' h
        · exact Finset.disjoint_left.1 hkTh h' h
  case pcFree => exact hI.pcFree
  case pcD => exact hI.pcD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  case pcApart =>
    have hPB : Disjoint gh.Pc B := (hBD.mono_right hI.pcD).symm
    have hPF : Disjoint gh.Pc y.env.free := hpf
    have h0 := hI.pcApart
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    have h0a := Finset.disjoint_left.1 h0 ha
    simp only [Finset.mem_union, not_or] at h0a ha'
    rcases ha' with ((((h | h) | h) | h) | h) | h
    · exact h0a.1.1.1.1.1 h
    · exact h0a.1.1.1.1.2 h
    · exact h0a.1.1.1.2 h
    · have := htbl (Finset.mem_union_left _ h)
      simp only [Finset.mem_union] at this
      rcases this with ((h | h) | h) | h
      · exact h0a.1.1.2 h
      · exact h0a.1.2 h
      · exact Finset.disjoint_left.1 hPB ha h
      · exact Finset.disjoint_left.1 hPF ha h
    · have := htbl (Finset.mem_union_right _ h)
      simp only [Finset.mem_union] at this
      rcases this with ((h | h) | h) | h
      · exact h0a.1.1.2 h
      · exact h0a.1.2 h
      · exact Finset.disjoint_left.1 hPB ha h
      · exact Finset.disjoint_left.1 hPF ha h
    · rcases hpriv with hp | ⟨-, hp⟩
      · rw [hp] at h; exact h0a.2 h
      · have := hp h
        simp only [Finset.mem_union] at this
        rcases this with (h | h) | h
        · exact h0a.2 h
        · exact Finset.disjoint_left.1 hPB ha h
        · exact Finset.disjoint_left.1 hPF ha h
  case tokOut => rw [hσpt.2]; exact hI.tokOut
  case tsOld =>
    rw [hσpt.1]
    intro s c p hs
    rcases hpriv with hp | ⟨-, hp⟩
    · rw [hp]; exact hI.tsOld s c p hs
    · refine Finset.disjoint_left.2 fun a ha ha' => ?_
      have h := hp ha'
      simp only [Finset.mem_union] at h
      rcases h with (h | h) | h
      · exact Finset.disjoint_left.1 (hI.tsOld s c p hs) ha h
      · exact Finset.disjoint_left.1 hBD h ((Cfg.supports_thr hσD hs).2.2 (tkn_subset_supp p ha))
      · exact Finset.disjoint_left.1 (hthrF s c p hs) ha h
  case privThr => rw [hσpt.1]; exact hI.privThr
  case parkRest => exact hI.parkRest
  case parkLk => exact hI.parkLk
  case parkPriv => exact hI.parkPriv
  case bdWait => exact hI.bdWait
  case shWait =>
    show Disjoint (supp (𝔸 := 𝔸) (shown ⟨y.pool, pr1, e1, y.wait, y.priv, y.bound,
      y.seen ∪ B ∪ l.names, y.park⟩).2) y.wait
    rw [← hg₁]
    have hsg : supp (𝔸 := 𝔸) g₁.2 ⊆ supp g.2 ∪ l.names := by
      rcases hmc with ⟨-, rfl, -, h⟩ | ⟨lb, T', -, rfl, -, hact⟩
      · rw [h]; exact Finset.subset_union_left
      · exact (EAct.supp_sub hact)
    rw [hg] at hsg
    exact Finset.disjoint_left.2 fun a ha haw => by
      rcases Finset.mem_union.1 (hsg ha) with h | h
      · exact Finset.disjoint_left.1 hI.shWait h haw
      · exact Finset.disjoint_left.1 hlw h haw
  case cpRun => exact hI.cpRun
  case deadRun => exact hI.deadRun
  case tkFree => exact Finset.disjoint_empty_right _
  case gFree => exact Finset.disjoint_empty_right _
  case restThr => rw [hσpt.1]; exact hI.restThr
  case libTok =>
    rw [hσpt.2]
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    have h := hids ha'
    simp only [Finset.mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact Finset.disjoint_left.1 hI.libTok ha (Finset.mem_union_left _ h)
    · exact Finset.disjoint_left.1 hI.libTok ha (Finset.mem_union_right _ h)
    · exact Finset.disjoint_left.1 hBD h (hσtk ha)
    · exact Finset.disjoint_left.1 hkTok ha h
  case cpLk =>
    intro ℓ R' r h1 h2
    have h0 := hI.cpLk ℓ R' r h1 h2
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact h0
    · show T'.lk.val ℓ = _
      have hts := (EAct.tblStep hact)
      by_cases hn : (Lbl.TouchesLk lb) → ℓ ≠ (Lbl.ent lb)
      · rw [TblStep.lk_eq hts hn]; exact h0
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        rw [hl0] at hok
        obtain ⟨T₀, T₀', hact0⟩ := hok
        cases lb with
        | newlock a R₁ r₁ => exact absurd (h0.symm.trans hts.1) (by simp)
        | acquire a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | destroy a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | release a r₁ =>
          obtain ⟨p₀, cl, hh, hj⟩ := (EAct.entTok hact0)
          exact (hcopy a R' r h1 h2 p₀ cl hh hj).elim
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
  case deadLk =>
    intro ℓ hℓ
    obtain ⟨h1, R', h0⟩ := hI.deadLk ℓ hℓ
    refine ⟨h1, R', ?_⟩
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact h0
    · show T'.lk.val ℓ = _
      have hts := (EAct.tblStep hact)
      by_cases hn : (Lbl.TouchesLk lb) → ℓ ≠ (Lbl.ent lb)
      · rw [TblStep.lk_eq hts hn]; exact h0
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        rw [hl0] at hok
        obtain ⟨T₀, T₀', hact0⟩ := hok
        cases lb with
        | newlock a R₁ r₁ => exact absurd (h0.symm.trans hts.1) (by simp)
        | acquire a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | destroy a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | release a r₁ =>
          obtain ⟨p₀, cl, hh, hj⟩ := (EAct.entTok hact0)
          exact absurd (hparkCell a hℓ) (ojoin_ne_none_r (cells_at hj a) (by simp [cell]))
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
  case cpTh =>
    intro a ha hap
    obtain ⟨h1, h2, Q, p, h3, h4⟩ := hI.cpTh a ha hap
    refine ⟨hσpt.1 ▸ h1, h2, Q, p, h3, ?_⟩
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact h4
    · show T'.th.val a = none ∨ T'.th.val a = some (Q, .running)
      have hts := (EAct.tblStep hact)
      by_cases hn : ¬ (Lbl.TouchesLk lb) → a ≠ (Lbl.ent lb)
      · rw [TblStep.th_eq hts hn]; exact h4
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        have hok' := hok
        rw [hl0] at hok'
        obtain ⟨T₀, T₀', hact0⟩ := hok'
        cases lb with
        | fork b Q₁ =>
          have hb : b ∈ B := hmade (by rw [hl0]; delta MvLbl.made; simp [Lbl.made])
          exact (Finset.disjoint_left.1 hBD hb ((cfg_dom_sub hyP).2.1 ha)).elim
        | stop b pq =>
          rcases hts with ⟨Q₁, -, -, -⟩ | ⟨-, rfl⟩
          · obtain ⟨g₀, Q₂, hj⟩ := (EAct.entTok hact0)
            exact absurd (hparkRun b (hI.cpRun b ha hap))
              (ojoin_ne_none_r (runs_at hj b) (by simp [runTok]))
          · exact h4
        | join b pq =>
          obtain ⟨Q₁, hQ, -⟩ := hts
          rcases h4 with h | h
          · exact absurd (h.symm.trans hQ) (by simp)
          · have := h.symm.trans hQ; simp at this
        | detach b =>
          obtain ⟨Q₁, e, -, -, rfl⟩ := hts
          left; simp [Tbl.thDel, Lbl.ent]
        | newlock => exact (hlk trivial).elim
        | acquire => exact (hlk trivial).elim
        | release => exact (hlk trivial).elim
        | destroy => exact (hlk trivial).elim
  case deadTh =>
    intro a ha
    obtain ⟨h1, Q, h0⟩ := hI.deadTh a ha
    refine ⟨h1, ?_⟩
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact ⟨Q, h0⟩
    · show ∃ Q, T'.th.val a = some (Q, .running)
      have hts := (EAct.tblStep hact)
      by_cases hn : ¬ (Lbl.TouchesLk lb) → a ≠ (Lbl.ent lb)
      · rw [TblStep.th_eq hts hn]; exact ⟨Q, h0⟩
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        have hok' := hok
        rw [hl0] at hok'
        obtain ⟨T₀, T₀', hact0⟩ := hok'
        cases lb with
        | fork b Q₁ => exact absurd (h0.symm.trans hts.1) (by simp)
        | stop b pq =>
          rcases hts with ⟨Q₁, -, -, -⟩ | ⟨-, rfl⟩
          · obtain ⟨g₀, Q₂, hj⟩ := (EAct.entTok hact0)
            exact absurd (hparkRun b (hI.deadRun b ha))
              (ojoin_ne_none_r (runs_at hj b) (by simp [runTok]))
          · exact ⟨Q, h0⟩
        | join b pq =>
          obtain ⟨Q₁, hQ, -⟩ := hts
          have := h0.symm.trans hQ; simp at this
        | detach b =>
          obtain ⟨p₀, Q₂, hj⟩ := (EAct.entTok hact0)
          exact absurd (hparkHdl b ha) (ojoin_ne_none_r (hdls_at hj b) (by simp [hdl]))
        | newlock => exact (hlk trivial).elim
        | acquire => exact (hlk trivial).elim
        | release => exact (hlk trivial).elim
        | destroy => exact (hlk trivial).elim
  case libOld => exact hOld
  case libPrivThr =>
    rw [hσpt.1]
    exact (hdisjPriv _ (hI.libPrivThr.symm) (cfg_dom_sub hσD).2.2.1
      hkPool).symm
  case tsLkOld =>
    intro ℓ R' e he
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact hdisjPriv _ (hI.tsLkOld ℓ R' e he) ((tkn_subset_supp _).trans (supp_lk_part hσD he))
        (hlkF ℓ R' e he)
    · rw [hnodePriv lb hl0]
      change T'.lk.val ℓ = _ at he
      have hts := (EAct.tblStep hact)
      by_cases hn : (Lbl.TouchesLk lb) → ℓ ≠ (Lbl.ent lb)
      · rw [TblStep.lk_eq hts hn] at he; exact hI.tsLkOld ℓ R' e he
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        cases lb with
        | newlock a R₁ r₁ =>
          obtain ⟨-, rfl, hsub, -⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact (hsubE r₁ hsub).mono_right Finset.subset_union_right
        | acquire a r₁ =>
          obtain ⟨R₁, -, rfl⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          simp [LockE.part, tkn_eq_tk, tk_emp]
        | release a r₁ =>
          obtain ⟨R₁, -, rfl, hsub⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact (hsubE r₁ hsub).mono_right Finset.subset_union_right
        | destroy a r₁ =>
          obtain ⟨R₁, -, rfl⟩ := hts
          simp [Tbl.lkDel, Lbl.ent] at he
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
  case tsLkOut =>
    intro ℓ hℓ R' e he
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · have h := hI.tsLkOut ℓ hℓ R' e he
      exact ⟨hpcPriv _ h.1 ((tkn_subset_supp _).trans (supp_lk_part hσD he))
        (hlkF ℓ R' e he), h.2⟩
    · rw [hnodePriv lb hl0]
      change T'.lk.val ℓ = _ at he
      have hts := (EAct.tblStep hact)
      by_cases hn : (Lbl.TouchesLk lb) → ℓ ≠ (Lbl.ent lb)
      · rw [TblStep.lk_eq hts hn] at he; exact hI.tsLkOut ℓ hℓ R' e he
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        cases lb with
        | newlock a R₁ r₁ =>
          obtain ⟨-, rfl, hsub, hr₁⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hsubE r₁ hsub, fun p hp => ?_⟩
          have e' : tkn p = tkn r₁ := H.tokSame _ p r₁ hp hr₁
          rw [e']
          exact (hsubE r₁ hsub).mono_right Finset.subset_union_left
        | acquire a r₁ =>
          obtain ⟨R₁, hR₁, rfl⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨by simp [LockE.part, tkn_eq_tk, tk_emp], (hI.tsLkOut _ hℓ _ _ hR₁).2⟩
        | release a r₁ =>
          obtain ⟨R₁, hR₁, rfl, hsub⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨hsubE r₁ hsub, (hI.tsLkOut _ hℓ _ _ hR₁).2⟩
        | destroy a r₁ =>
          obtain ⟨R₁, -, rfl⟩ := hts
          simp [Tbl.lkDel, Lbl.ent] at he
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
  case tsThOld =>
    intro a Q e he
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact hdisjPriv _ (hI.tsThOld a Q e he) ((tkn_subset_supp _).trans (supp_th_part hσD he))
        (hthF a Q e he)
    · rw [hnodePriv lb hl0]
      change T'.th.val a = _ at he
      have hts := (EAct.tblStep hact)
      by_cases hn : ¬ (Lbl.TouchesLk lb) → a ≠ (Lbl.ent lb)
      · rw [TblStep.th_eq hts hn] at he; exact hI.tsThOld a Q e he
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        cases lb with
        | fork b Q₁ =>
          obtain ⟨-, rfl⟩ := hts
          simp only [Tbl.thIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          simp [ThrE.part, tkn_eq_tk, tk_emp]
        | stop b pq =>
          rcases hts with ⟨Q₁, -, rfl, hsub⟩ | ⟨-, rfl⟩
          · simp only [Tbl.thIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
              Prod.mk.injEq] at he
            obtain ⟨-, rfl⟩ := he
            exact (hsubE pq hsub).mono_right Finset.subset_union_right
          · exact hI.tsThOld _ Q e he
        | join b pq =>
          obtain ⟨Q₁, -, rfl⟩ := hts
          simp [Tbl.thDel, Lbl.ent] at he
        | detach b =>
          obtain ⟨Q₁, e₁, -, -, rfl⟩ := hts
          simp [Tbl.thDel, Lbl.ent] at he
        | newlock => exact (hlk trivial).elim
        | acquire => exact (hlk trivial).elim
        | release => exact (hlk trivial).elim
        | destroy => exact (hlk trivial).elim
  case tsThOut =>
    intro a ha Q e he
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact hpcPriv _ (hI.tsThOut a ha Q e he) ((tkn_subset_supp _).trans (supp_th_part hσD he))
        (hthF a Q e he)
    · rw [hnodePriv lb hl0]
      change T'.th.val a = _ at he
      have hts := (EAct.tblStep hact)
      by_cases hn : ¬ (Lbl.TouchesLk lb) → a ≠ (Lbl.ent lb)
      · rw [TblStep.th_eq hts hn] at he; exact hI.tsThOut a ha Q e he
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        cases lb with
        | fork b Q₁ =>
          obtain ⟨-, rfl⟩ := hts
          simp only [Tbl.thIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          simp [ThrE.part, tkn_eq_tk, tk_emp]
        | stop b pq =>
          rcases hts with ⟨Q₁, -, rfl, hsub⟩ | ⟨-, rfl⟩
          · simp only [Tbl.thIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
              Prod.mk.injEq] at he
            obtain ⟨-, rfl⟩ := he
            exact hsubE pq hsub
          · exact hI.tsThOut _ ha Q e he
        | join b pq =>
          obtain ⟨Q₁, -, rfl⟩ := hts
          simp [Tbl.thDel, Lbl.ent] at he
        | detach b =>
          obtain ⟨Q₁, e₁, -, -, rfl⟩ := hts
          simp [Tbl.thDel, Lbl.ent] at he
        | newlock => exact (hlk trivial).elim
        | acquire => exact (hlk trivial).elim
        | release => exact (hlk trivial).elim
        | destroy => exact (hlk trivial).elim
  case tsEnv =>
    rw [tkn_join hR']
    refine Finset.disjoint_union_left.2 ⟨?_, hprodPriv.mono_left (tkn_right hR)⟩
    rcases hmc with ⟨-, rfl, rfl, -⟩ | ⟨lb, T', -, rfl, rfl, hact⟩
    · have e : tkn ((Env.liberal M sem E F).part e1) =
          tkn ((Env.liberal M sem E F).part y.env) := by
        have h : ((Env.liberal M sem E F).part e1).2 =
            ((Env.liberal M sem E F).part y.env).2 := hok
        unfold tkn; rw [h]
      rw [e]; exact hprodPriv.mono_left (tkn_subset_of_join hR)
    · rw [hnodePriv lb rfl]
      have hok' := hok
      obtain ⟨T₀, T₀', hact0⟩ := hok'
      have hts := (EAct.tblStep hact)
      refine Finset.disjoint_left.2 fun a ha ha' => ?_
      have h := (EAct.tkn_sub' hact0) ha
      simp only [Finset.mem_union] at h
      rcases h with (h | h) | h
      · exact Finset.disjoint_left.1 hI.tsEnv (tkn_subset_of_join hR h) ha'
      · have hb : a ∈ B := hmade h
        rcases Finset.mem_union.1 ha' with h' | h'
        · exact Finset.disjoint_left.1 hBD hb (hI.pcD h')
        · exact Finset.disjoint_left.1 hBD hb (hoPv h')
      · cases lb with
        | acquire b r =>
          obtain ⟨R₁, hR₁, -⟩ := hts
          have hb := hentPc (.acquire b r) rfl rfl
          exact Finset.disjoint_left.1 (hI.tsLkOut b hb R₁ _ hR₁).1 h ha'
        | destroy b r =>
          obtain ⟨R₁, hR₁, -⟩ := hts
          have hb := hentPc (.destroy b r) rfl rfl
          exact Finset.disjoint_left.1 (hI.tsLkOut b hb R₁ _ hR₁).1 h ha'
        | join b pq =>
          obtain ⟨Q₁, hQ₁, -⟩ := hts
          have hb := hentPc (.join b pq) rfl rfl
          exact Finset.disjoint_left.1 (hI.tsThOut b hb Q₁ _ hQ₁) h ha'
        | fork => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
        | stop => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
        | detach => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
        | newlock => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
        | release => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
  case cpFree =>
    intro ℓ R' r h1 h2
    obtain ⟨cl0, hcl0, hnh0⟩ : ∃ cl : LCell Fml, y.prod.2.2.1.val ℓ = some cl ∧ cl.held = false :=
      hI.cpFree ℓ R' r h1 h2
    have hRgl := cells_at hR ℓ
    rw [hcl0] at hRgl
    have hR1 := cells_at hR' ℓ
    have hd0 := (ojoin_hd hRgl).1
    have hd0' : (ohd (((Env.liberal M sem E F).part y.env).2.2.1.val ℓ) ||
        ohd (R.2.2.1.val ℓ)) = false := by rw [← hd0]; simp [ohd, hnh0]
    rw [Bool.or_eq_false_iff] at hd0'
    obtain ⟨hglF, hRF⟩ := hd0'
    have hshown1 : g₁.2.2.1.val ℓ = (pr1.2.2.1.val ℓ).map fun c => c.setHeld true := by
      rw [show g₁.2.2.1.val ℓ = _ from congrArg (fun t : Tok 𝔸 Fml => t.2.1.val ℓ) hg₁]
      refine LzSt.shown_cell _ (e := (R', .free r)) ?_ rfl ?_
      · exact h1
      · exact h2
    have hgℓ : g.2.2.1.val ℓ = some (cl0.setHeld true) := by
      rw [show g.2.2.1.val ℓ = _ from congrArg (fun t : Tok 𝔸 Fml => t.2.1.val ℓ) hg]
      rw [LzSt.shown_cell y h1 rfl h2, hcl0]
      rfl
    suffices hsuf : pr1.2.2.1.val ℓ ≠ none ∧ ohd (pr1.2.2.1.val ℓ) = false by
      obtain ⟨hne, hhd⟩ := hsuf
      cases hc : pr1.2.2.1.val ℓ with
      | none => exact absurd hc hne
      | some c => exact ⟨c, rfl, by rw [hc] at hhd; exact hhd⟩
    rcases hmc with ⟨-, rfl, rfl, -⟩ | ⟨lb, T', rfl, rfl, rfl, hact⟩
    · have h : ((Env.liberal M sem E F).part e1).2 =
          ((Env.liberal M sem E F).part y.env).2 := hok
      have e : ((Env.liberal M sem E F).part e1).2.2.1.val ℓ =
          ((Env.liberal M sem E F).part y.env).2.2.1.val ℓ := by rw [h]
      rw [e] at hR1
      rw [OJoin.func hR1 hRgl]
      exact ⟨by simp, by simp [ohd, hnh0]⟩
    · have hn : (Lbl.TouchesLk lb) → ℓ ≠ (Lbl.ent lb) := by
        intro hlk he
        subst he
        have h0 := hI.cpLk _ R' r h1 h2
        have hts := (EAct.tblStep hact)
        have hok' := hok
        obtain ⟨T₀, T₀', hact0⟩ := hok'
        cases lb with
        | newlock a R₁ r₁ => exact absurd (h0.symm.trans hts.1) (by simp)
        | acquire a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | destroy a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | release a r₁ =>
          obtain ⟨p₀, cl, hh, hj⟩ := (EAct.entTok hact0)
          exact hcopy a R' r h1 h2 p₀ cl hh hj
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
      obtain ⟨T₀, T₀', hact0⟩ := hok
      obtain ⟨c, gv, hc1, hc2, hgv⟩ := (EAct.cells hact0) ℓ hn
      obtain ⟨cg, gvg, hg1, hg2, hgvg⟩ := (EAct.cells hact) ℓ hn
      have htk := htkNH lb T' hact ℓ (by rw [hgℓ]; rfl)
      have hcg := (ojoin_hd hc1).1
      rw [hglF] at hcg
      have hcF : ohd c = false := by
        cases h : ohd c
        · rfl
        · rw [h, Bool.true_or] at hcg; exact absurd hcg (by simp)
      have hgvF : ohd gv = false := by
        rw [hcF, Bool.false_or] at hcg; exact hcg.symm
      have hgl'F : ohd (((Env.liberal M sem E F).part e1).2.2.1.val ℓ) = false := by
        rw [(ojoin_hd hc2).1, hcF, htk]; rfl
      refine ⟨?_, by rw [(ojoin_hd hR1).1, hgl'F, hRF]; rfl⟩
      rcases hgv with rfl | hgv
      · have hcgl : ((Env.liberal M sem E F).part y.env).2.2.1.val ℓ = c :=
          OJoin.none_right_iff.1 hc1
        by_cases hgn : c = none
        · rw [hcgl, hgn] at hRgl
          have hRs : R.2.2.1.val ℓ = some cl0 := (OJoin.none_left_iff.1 hRgl).symm
          exact ojoin_ne_none_r hR1 (by rw [hRs]; simp)
        · exact ojoin_ne_none hR1 (ojoin_ne_none hc2 hgn)
      · have hgvgF : ohd gvg = false := by
          rcases hgvg with rfl | hgvg
          · rfl
          · rw [hgvg, ← hgv]; exact hgvF
        have hcgT : ohd cg = true := by
          have := (ojoin_hd hg1).1
          rw [hgℓ, hgvgF, Bool.or_false] at this
          exact this.symm
        have hcgne : cg ≠ none := by
          intro h; rw [h] at hcgT; simp [ohd] at hcgT
        have hg1ne := ojoin_ne_none hg2 hcgne
        intro hp
        rw [hshown1, hp] at hg1ne
        exact hg1ne rfl

theorem proof_backInv_env_make (H : BackHyp M sem E own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hlb : LbThr M sem E y.env B N l₀ x₁.env)
    (hok : MvOk sem ((Env.liberal M sem E F).part y.env) l₀ ((Env.liberal M sem E F).part x₁.env))
    (hprod : BigJoin (y.pool.part ((Env.liberal M sem E F).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (htf : Disjoint (tkn y.prod) y.env.free) (hpf : Disjoint gh.Pc y.env.free)
    (hseenF : y.env.free ⊆ y.seen) (hwF : Disjoint y.env.free y.wait)
    (hkf : Disjoint (σ.pool.dom ∪ σ.tok.dom ∪ σ.lk.dom ∪ σ.th.dom) y.env.free)
    (hthrF : ∀ s c p, σ.pool.val s = some (c, p) → Disjoint (tkn p) y.env.free)
    (hlkF : ∀ ℓ R e, σ.lk.val ℓ = some (R, e) → Disjoint (tkn e.part) y.env.free)
    (hthF : ∀ a Q e, σ.th.val a = some (Q, e) → Disjoint (tkn e.part) y.env.free) :
    BackInv sem own G gh D σ (SSA.Vc314fd3e.SC.Pool.LzSt.noFree y) ((Env.liberal M sem E F).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty →
    g.2 = (shown y).2 → g₁.2 = (shown x₁).2 →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁)
      ((Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) := by
  obtain ⟨hlib, hfree, hpriv, hthr, hids, htbl, hsup, hmade, hold⟩ := SSA.SC.Pool.LbThr.facts H hlb
  exact proof_fmk_core H hl (acc := false) (Or.inl ⟨hlb, fun h => by cases h⟩) hok hprod hkeep
    hlib hfree hpriv hthr hids htbl hsup hmade hold htf hpf hseenF hwF hkf hthrF hlkF hthF

end

end SSA.V76b54c82.SC.Pool
