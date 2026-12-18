module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdStepNew.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThr.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdThrBaseA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrBaseA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt stripTok)
open _root_.SSA.V086d6bf5.SC.Pool (fwd_bstep_keys fwd_move_keys fwd_move_slotFree fwdk_keyFree'
  fwdk_keys_of)
open _root_.SSA.V15c66f83.SC.Pool (RoundPool.out_empty supports_noFree)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl)
open _root_.SSA.V3d458426.SC.Pool (PrivOk fwdp_bstep_lk fwdp_bstep_pool fwdp_cpHeld fwdp_move
  fwdp_move_lk)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp Loose.move PreLink.refl backInv_thr_out)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf Env.rest  LzThr)
open _root_.SSA.Vf0941925.SC.Pool (LzSt.ftbOut Proph.ftb_out)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem FwdAtW.proof_ftb_inv {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hρ : r.2.2.1.pool ≠ FMap.empty) :
    r.2.1.out = FMap.empty ∧
      BackInv (Q := E.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
        ((Env.liberal M sem E F).part x.env) (E.part x.env.env) := by
  rcases hat.phase with ⟨h, -⟩ | ⟨-, ho, hI⟩
  · exact absurd h hρ
  · exact ⟨ho, hI⟩

theorem proof_fwdThr_out_atW {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr)
    {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {ρ ρ' : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {N : Finset 𝔸} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {sl : 𝔸} {Bl Nl : Finset 𝔸} {lbl : MvLbl 𝔸 W Fml Z} {l₀l : MvLbl 𝔸 W Fml Y}
    {xp : Cfg 𝔸 S W Fml Y} {xg : Part 𝔸 W Fml}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, g, o)) (Dl, σl, Sum.inl x))
    (hag : ∀ a ∈ D, θ' a = θ a) (hρ : ρ.pool ≠ FMap.empty)

    (hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, g, o)) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)))
    (hacc : acc = true → F o.env)

    (hFl : FitsAt sem σl (shown x) zl)
    (hll : LRel NoRes lbl l₀l) (hbsl : BStep M sem x.pool sl Bl Nl l₀l xp)
    (hmade : l₀l.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀l = .node (.release ℓ r) → x.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀l = .node (.stop a p) → stripTok x.priv p = p)
    (hprod : BigJoin (xp.part ((Env.liberal M sem E F).part x.env)) xp.slots xg)
    (hhid : Disjoint lbl.names x.env.free) (hw : Disjoint lbl.names x.wait)
    (hNs : Nl ⊆ x.seen ∪ Bl ∪ lbl.names)
    (hMl : Move sem σl (shown x) lbl σl' (shown ((LzSt.ftbOut x) xp xg Bl lbl)))
    (hFl' : Fits sem σl' (shown ((LzSt.ftbOut x) xp xg Bl lbl)))
    (hBl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))

    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s : Set 𝔸) σr' ∧
      Supports (↑s : Set 𝔸) ((ρ', g', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ' a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ' • σr') σl')
    (hpre : ∀ b ∈ pre, b.2 ∉ Bl ∪ lbl.names)
    (hrest : BackPool (bdPerm pre) σl' ((LzSt.ftbOut x) xp xg Bl lbl) (θ' • ρ'))
    (htbl : BackTbl (bdPerm pre) ∅ σl' ((LzSt.ftbOut x) xp xg Bl lbl)
      ((θ' • ρ').withTbl (θ' • σr').toTbl))
    (hrestTbl : ρ'.toTbl = Tbl.nil) (hrestOut : ρ'.out = FMap.empty)
    (hprodR : BigJoin (ρ'.part ((Env.liberal M sem E F).part o)) ρ'.slots g')
    (htk : Disjoint (tkn xg) x.env.free)
    (hρ' : ρ'.pool ≠ FMap.empty) (hout : σr'.out = FMap.empty)
    (hFr : Fits sem σr' g')
    (hcpShare : ShClause xp x.priv ((Env.liberal M sem E F).part x.env)) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
        (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl ((LzSt.ftbOut x) xp xg Bl lbl)) ∧
      FwdAtW M sem E own G Rs F τz d θ' pre gh ((LzSt.ftbOut x) xp xg Bl lbl)
        (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o))
        (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl ((LzSt.ftbOut x) xp xg Bl lbl)) := by
  have hat' := fwdAtW_reperm hat hag
  obtain ⟨hσo, hI⟩ := hat.proof_ftb_inv hρ
  have hlo : σl.out = FMap.empty := (RoundPool.out_empty hat.round) hσo
  have hlo' : σl'.out = FMap.empty := (RoundPool.out_empty hround) hout
  have hKx : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state

  have haccL : acc = true → F x.env.env := fun h => by
    have e : x.env = θ' • o := hat'.env
    rw [e]
    exact H.fEq θ' hat'.fixG _ (hacc h)
  have hmv : (Env.lazyOf M sem E G Rs F).move (Sum.inl x) Bl Nl lbl acc
      (Sum.inl ((LzSt.ftbOut x) xp xg Bl lbl)) := by
    show (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move x Bl Nl lbl acc ((LzSt.ftbOut x) xp xg Bl lbl)
    refine ⟨Or.inl ⟨LzThr.out hll hbsl hmade hrel hstp hprod, haccL, hhid⟩, hw, hw, hNs, ?_⟩
    intro a p he
    subst he
    cases hll
    exact hstp a p rfl
  have hmove : (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl ((LzSt.ftbOut x) xp xg Bl lbl)) :=
    EMove.mk hFl hmv hMl hFl' hBl

  have hI' := backInv_thr_out (y := (LzSt.noFree x)) (F := F) H.back hll hbsl hmade hrel hstp hprod
    (Finset.disjoint_empty_right _) hI
    hat.knownL.pool (supports_noFree hKx) hFl hw hw hMl hBl hlo hlo' rfl rfl

  have hmadeD : Disjoint lbl.made x.env.free := by
    rw [(LRel.made_noRes hll).trans hmade]; exact Finset.disjoint_empty_left _

  have hmade0 : lbl.made = ∅ := (LRel.made_noRes hll).trans hmade
  have hg0 : Disjoint (tkn (shown x)) x.priv := by
    have h := hat.slotPriv Slot.env Cfg.env_mem_slots
    simp only [Cfg.part] at h
    exact h
  have hm0 : Disjoint lbl.made x.pool.pool.dom := by
    rw [hmade0]; exact Finset.disjoint_empty_left _
  have hpo0 : PrivOk sem σl.toTbl x.priv x.pool.pool.dom := ⟨hat.privLk, hat.privTh⟩
  have hpo1 : PrivOk sem σl'.toTbl x.priv x.pool.pool.dom :=
    fwdp_move H.back.tokSame hMl hpo0 hg0 hm0
  have hpo : PrivOk sem σl'.toTbl x.priv xp.pool.dom := hpo1.anti (fwdp_bstep_pool hbsl hmade)
  have hcp := fwdp_cpHeld hat.cpHeld (fun _ _ _ h => fwdp_move_lk hMl h)
    (by rw [hmade0]; exact Finset.disjoint_empty_left _)
  have hxlk : xp.lk = x.pool.lk := fwdp_bstep_lk hbsl
  refine ⟨hmove, ?_⟩
  exact
    { fixG := hat'.fixG
      names := hnames
      restOut := hrestOut
      gKnown := hat.gKnown.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      st := rfl
      env := hat'.env
      round := hround
      proph := Proph.ftb_out hat.proph hpre
      every := hat.every
      rest := hrest
      tbl := htbl
      restTbl := hrestTbl
      preFst := hat.preFst
      thPriv := by
        have hth : xp.th = x.pool.th := by cases hbsl <;> rfl
        show xp.th.dom ⊆ x.priv
        rw [hth]; exact hat.thPriv
      prodR := hprodR
      phase := Or.inr ⟨hρ', hout, hI'⟩
      libFree := hat.libFree
      tkFree := htk
      gFree := hat.gFree
      keyFree := fwdk_keyFree' (fwd_move_keys hMl) (fwd_bstep_keys hbsl hmade) hat.keyFree hmadeD
      slotFree := fwd_move_slotFree hMl hFl hFl' (fwdk_keys_of hat.keyFree) hat.slotFree hmadeD
      privTk := hat.privTk
      freeSeen := hat.freeSeen.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      freeWait := hat.freeWait
      pcFreeL := fun _ => hat.pcFreeL hρ
      slotPriv := fwd_move_slotFree hMl hFl hFl' hat.priv_keys hat.slotPriv
        (by rw [hmade0]; exact Finset.disjoint_empty_left _)
      privLk := hpo.1
      privTh := hpo.2
      cpHeld := fun ℓ R hO => hcp ℓ R (by rw [← hxlk]; exact hO)
      cpShare := hcpShare
      loose := Loose.move hMl hFl hFl' hat.loose
      knownL := Known.move hat.knownL hmove
      knownR := Known.move hat.knownR hmvR
      fitL := hFl'
      fitR := hFr }

theorem proof_fwdThr_out_skelW {Jr : Zr → Part 𝔸 W Fml → Prop}
    {start : Prop} {B : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr}
    (H : FwdHyp M sem E own G Rs F τz d Jr)
    {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {ρ ρ' : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {N : Finset 𝔸} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {sl : 𝔸} {Bl Nl : Finset 𝔸} {lbl : MvLbl 𝔸 W Fml Z} {l₀l : MvLbl 𝔸 W Fml Y}
    {xp : Cfg 𝔸 S W Fml Y} {xg : Part 𝔸 W Fml}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, g, o)) (Dl, σl, Sum.inl x))
    (hag : ∀ a ∈ D, θ' a = θ a) (hρ : ρ.pool ≠ FMap.empty)

    (hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, g, o)) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)))
    (hacc : acc = true → F o.env)

    (hFl : FitsAt sem σl (shown x) zl)
    (hll : LRel NoRes lbl l₀l) (hbsl : BStep M sem x.pool sl Bl Nl l₀l xp)
    (hmade : l₀l.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀l = .node (.release ℓ r) → x.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀l = .node (.stop a p) → stripTok x.priv p = p)
    (hprod : BigJoin (xp.part ((Env.liberal M sem E F).part x.env)) xp.slots xg)
    (hhid : Disjoint lbl.names x.env.free) (hw : Disjoint lbl.names x.wait)
    (hNs : Nl ⊆ x.seen ∪ Bl ∪ lbl.names)
    (hMl : Move sem σl (shown x) lbl σl' (shown ((LzSt.ftbOut x) xp xg Bl lbl)))
    (hFl' : Fits sem σl' (shown ((LzSt.ftbOut x) xp xg Bl lbl)))
    (hBl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))

    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s : Set 𝔸) σr' ∧
      Supports (↑s : Set 𝔸) ((ρ', g', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ' a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ' • σr') σl')
    (hpre : ∀ b ∈ pre, b.2 ∉ Bl ∪ lbl.names)
    (hrest : BackPool (bdPerm pre) σl' ((LzSt.ftbOut x) xp xg Bl lbl) (θ' • ρ'))
    (htbl : BackTbl (bdPerm pre) ∅ σl' ((LzSt.ftbOut x) xp xg Bl lbl)
      ((θ' • ρ').withTbl (θ' • σr').toTbl))
    (hrestTbl : ρ'.toTbl = Tbl.nil) (hrestOut : ρ'.out = FMap.empty)
    (hprodR : BigJoin (ρ'.part ((Env.liberal M sem E F).part o)) ρ'.slots g')
    (htk : Disjoint (tkn xg) x.env.free)
    (hρ' : ρ'.pool ≠ FMap.empty) (hout : σr'.out = FMap.empty)
    (hFr : Fits sem σr' g')
    (hcpShare : ShClause xp x.priv ((Env.liberal M sem E F).part x.env)) :
    FwdMoveToW M sem E own G Rs F τz d θ pre x start D (ρ, g, o) B N lb acc False
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)) (Dl, σl, Sum.inl x) := by
  obtain ⟨hmove, hat'⟩ := proof_fwdThr_out_atW H hat hag hρ hmvR hacc hFl hll hbsl hmade hrel hstp hprod hhid hw hNs
      hMl hFl' hBl hnames hround hpre hrest htbl hrestTbl hrestOut hprodR htk hρ' hout hFr
      hcpShare
  have hxlk : xp.lk = x.pool.lk := fwdp_bstep_lk hbsl
  have hxth : xp.th = x.pool.th := by cases hbsl <;> rfl
  have hlands := lands_frame (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x _ _) hat' hMl
    hxlk hxth rfl rfl
  have hstep : LzStepTo M sem E G Rs F (θ' • σr').toTbl ((LzSt.ftbOut x) xp xg Bl lbl).env.free
      ((LzSt.ftbOut x) xp xg Bl lbl).seen (Dl, σl, Sum.inl x)
      (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl ((LzSt.ftbOut x) xp xg Bl lbl)) :=
    LzStepTo.mk' hMl Finset.subset_union_right hhid hlands
  have hsub : (bdPerm pre • xp).pool.dom ⊆ (bdPerm pre • x.pool).pool.dom := by
    show (bdPerm pre • xp.pool).dom ⊆ (bdPerm pre • x.pool.pool).dom
    rw [FMap.smul_dom, FMap.smul_dom]
    exact Finset.map_subset_map.2 (fwdp_bstep_pool hbsl hmade)
  have hrec : MvRec M sem E F d θ pre x θ' pre ((LzSt.ftbOut x) xp xg Bl lbl) start D Dl (ρ, g, o)
      (ρ', g', o) B N lb acc False := by
    refine MvRec.of_own PreLink.refl Finset.Subset.rfl
      (fun a ha => Or.inl (thr_of_back (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x _ _)
        hrest hag hsub a ha)) (fun m e h => ?_) (fun m e h => ?_)
    · have e1 : (bdPerm pre • xp).lk = (bdPerm pre • x.pool).lk := by
        show bdPerm pre • xp.lk = bdPerm pre • x.pool.lk
        rw [hxlk]
      rw [← e1]; exact h
    · have e1 : (bdPerm pre • xp).th = (bdPerm pre • x.pool).th := by
        show bdPerm pre • xp.th = bdPerm pre • x.pool.th
        rw [hxth]
      rw [← e1]; exact h
  exact ⟨θ', pre, gh, _, _, _, hmove, hstep, Relation.ReflTransGen.refl, fun a ha _ => hag a ha,
    hat', hrec⟩

theorem proof_fwdThr_out_skel {Jr : Zr → Part 𝔸 W Fml → Prop}
    {start : Prop} {B : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr}
    (H : FwdHyp M sem E own G Rs F τz d Jr)
    {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {ρ ρ' : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {N : Finset 𝔸} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {sl : 𝔸} {Bl Nl : Finset 𝔸} {lbl : MvLbl 𝔸 W Fml Z} {l₀l : MvLbl 𝔸 W Fml Y}
    {xp : Cfg 𝔸 S W Fml Y} {xg : Part 𝔸 W Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, g, o)) (Dl, σl, Sum.inl x))
    (hag : ∀ a ∈ D, θ' a = θ a) (hρ : ρ.pool ≠ FMap.empty)

    (hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, g, o)) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)))
    (hacc : acc = true → F o.env)

    (hFl : FitsAt sem σl (shown x) zl)
    (hll : LRel NoRes lbl l₀l) (hbsl : BStep M sem x.pool sl Bl Nl l₀l xp)
    (hmade : l₀l.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀l = .node (.release ℓ r) → x.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀l = .node (.stop a p) → stripTok x.priv p = p)
    (hprod : BigJoin (xp.part ((Env.liberal M sem E F).part x.env)) xp.slots xg)
    (hhid : Disjoint lbl.names x.env.free) (hw : Disjoint lbl.names x.wait)
    (hNs : Nl ⊆ x.seen ∪ Bl ∪ lbl.names)
    (hMl : Move sem σl (shown x) lbl σl' (shown ((LzSt.ftbOut x) xp xg Bl lbl)))
    (hFl' : Fits sem σl' (shown ((LzSt.ftbOut x) xp xg Bl lbl)))
    (hBl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))

    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s : Set 𝔸) σr' ∧
      Supports (↑s : Set 𝔸) ((ρ', g', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ' a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ' • σr') σl')
    (hpre : ∀ b ∈ pre, b.2 ∉ Bl ∪ lbl.names)
    (hrest : BackPool (bdPerm pre) σl' ((LzSt.ftbOut x) xp xg Bl lbl) (θ' • ρ'))
    (htbl : BackTbl (bdPerm pre) ∅ σl' ((LzSt.ftbOut x) xp xg Bl lbl)
      ((θ' • ρ').withTbl (θ' • σr').toTbl))
    (hrestTbl : ρ'.toTbl = Tbl.nil) (hrestOut : ρ'.out = FMap.empty)
    (hdirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), xp.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x.priv → CpReason xp.lk x.priv (x.wait ∪ x.env.free) ℓ)
    (hprodR : BigJoin (ρ'.part ((Env.liberal M sem E F).part o)) ρ'.slots g')
    (htk : Disjoint (tkn xg) x.env.free)
    (hρ' : ρ'.pool ≠ FMap.empty) (hout : σr'.out = FMap.empty)
    (hFr : Fits sem σr' g')
    (hcpShare : ShClause xp x.priv ((Env.liberal M sem E F).part x.env)) :
    FwdMoveTo M sem E own G Rs F τz d θ pre x start D (ρ, g, o) B N lb acc False
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)) (Dl, σl, Sum.inl x) := by
  obtain ⟨hmove, hat'⟩ := proof_fwdThr_out_atW H hat.toFwdAtW hag hρ hmvR hacc hFl hll hbsl hmade hrel hstp hprod hhid hw hNs
      hMl hFl' hBl hnames hround hpre hrest htbl hrestTbl hrestOut hprodR htk hρ' hout hFr
      hcpShare
  have hxlk : xp.lk = x.pool.lk := fwdp_bstep_lk hbsl
  have hxth : xp.th = x.pool.th := by cases hbsl <;> rfl
  have hlands := lands_frame hat.toFwdAtW hat' hMl
    hxlk hxth rfl rfl
  have hstep : LzStepTo M sem E G Rs F (θ' • σr').toTbl ((LzSt.ftbOut x) xp xg Bl lbl).env.free
      ((LzSt.ftbOut x) xp xg Bl lbl).seen (Dl, σl, Sum.inl x)
      (Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1, σl', Sum.inl ((LzSt.ftbOut x) xp xg Bl lbl)) :=
    LzStepTo.mk' hMl Finset.subset_union_right hhid hlands
  have hsub : (bdPerm pre • xp).pool.dom ⊆ (bdPerm pre • x.pool).pool.dom := by
    show (bdPerm pre • xp.pool).dom ⊆ (bdPerm pre • x.pool.pool).dom
    rw [FMap.smul_dom, FMap.smul_dom]
    exact Finset.map_subset_map.2 (fwdp_bstep_pool hbsl hmade)
  have hrec : MvRec M sem E F d θ pre x θ' pre ((LzSt.ftbOut x) xp xg Bl lbl) start D Dl (ρ, g, o)
      (ρ', g', o) B N lb acc False := by
    refine MvRec.of_own PreLink.refl Finset.Subset.rfl
      (fun a ha => Or.inl (thr_of_back hat.toFwdAtW
        hrest hag hsub a ha)) (fun m e h => ?_) (fun m e h => ?_)
    · have e1 : (bdPerm pre • xp).lk = (bdPerm pre • x.pool).lk := by
        show bdPerm pre • xp.lk = bdPerm pre • x.pool.lk
        rw [hxlk]
      rw [← e1]; exact h
    · have e1 : (bdPerm pre • xp).th = (bdPerm pre • x.pool).th := by
        show bdPerm pre • xp.th = bdPerm pre • x.pool.th
        rw [hxth]
      rw [← e1]; exact h
  exact ⟨θ', pre, gh, _, _, _, hmove, hstep, Relation.ReflTransGen.refl, fun a ha _ => hag a ha,
    { hat' with dirty := hdirty }, hrec⟩

end

end SSA.V7f394f5c.SC.Pool
