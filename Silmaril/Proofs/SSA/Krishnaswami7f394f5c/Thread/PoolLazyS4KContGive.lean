module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHyp.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepSkel.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KContGive
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Step.eq_ret)
open _root_.SSA.V15c66f83.SC.Pool (RoundPool.out_empty)
open _root_.SSA.V76b54c82.SC.Pool (fitsAt_doret)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv TakeChain.nil sdDark)
open _root_.SSA.Vc314fd3e.SC.Pool (RoundPool)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_cg_given_cont {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) (s : 𝔸) (y : X)
    (r : Part 𝔸 W Fml) (o : Option Fml) (k : 𝔸) :
    k ∈ (MvLbl.cont (π s) (π • y) (π • r) (π • o) : MvLbl 𝔸 W Fml X).given ↔
      π⁻¹ k ∈ (MvLbl.cont s y r o : MvLbl 𝔸 W Fml X).given := by
  delta MvLbl.given; simp only [Finset.mem_union, Finset.mem_singleton, mem_supp_smul]
  constructor
  · rintro (h | h)
    · left; rw [h, FinPerm.inv_apply_self]
    · right; exact h
  · rintro (h | h)
    · left; rw [← h, FinPerm.apply_inv_self]
    · right; exact h

theorem proof_cg_out_cont {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) :
    ((σ.dropOut a).dropTok a).out.dom ⊆ σ.out.dom := by
  show (σ.out.erase a).dom ⊆ σ.out.dom
  rw [FMap.dom_erase]
  exact Finset.erase_subset _ _

theorem proof_s4ContGiveOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4ContGiveOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls θ pre gh x D σr σr' q q' B N s zz rp o z l acc lz hat hI hF hmv hMv hfit'
    hrs hlz
  obtain ⟨hout, rfl, -, -⟩ := Move.cont_inv hMv
  obtain ⟨p, hp, v, hv, -, hrv⟩ := hI.head
  have hpL : p ∈ Ls := List.mem_of_mem_head? hp
  have hRA := hI.rounds.rounds p.1 (List.mem_map_of_mem hpL)
  obtain ⟨ρ₁, hP, -⟩ := hRA.rel
  have hoe : p.1.2.2.1.out.dom = ∅ := hP.out_empty
  have hσr : σr = v.2.1 := congrArg Prod.fst hrv

  obtain ⟨σ₀, hσ₀, hσ₀p, hσr₀⟩ : ∃ σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A), σ₀ = p.1.2.2.1 ∧
      σ₀.pool.val s = some (Tree.ret zz, rp) ∧ σr = (σ₀.dropThr s).putOut s zz rp := by
    rcases hv with hv | ⟨-, -, hst⟩
    · exfalso
      subst hv
      rw [hσr] at hout
      have hm : s ∈ p.1.2.2.1.out.dom := FMap.mem_dom_of_eq_some hout
      rw [hoe] at hm
      exact Finset.notMem_empty _ hm
    · generalize hw : p.1.2 = w at hst hoe
      cases hst with
      | @mk D₀ σ₀ σ₁ q₀ s₀ B₀ N₀ z₀ hF₀ hs₀ hd₀ =>
        simp only at hσr hoe
        subst hσr
        by_cases hret : ∃ (x' : Y ⊕ A) (p' : Part 𝔸 W Fml),
            σ₀.pool.val s₀ = some (Tree.ret x', p')
        · obtain ⟨x', p', hx⟩ := hret
          obtain ⟨-, rfl⟩ := Step.eq_ret hs₀ hx
          by_cases hss : s = s₀
          · subst hss
            have e : some (x', p') = some (zz, rp) := by
              rw [← hout]; simp [Cfg.putOut]
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
            exact ⟨σ₀, rfl, hx, rfl⟩
          · exfalso
            have h1 : σ₀.out.val s = some (zz, rp) := by
              rw [← hout]; simp [Cfg.putOut, Cfg.dropThr, FMap.val_insert_of_ne _ hss]
            have hm : s ∈ σ₀.out.dom := FMap.mem_dom_of_eq_some h1
            rw [hoe] at hm
            exact Finset.notMem_empty _ hm
        · exfalso
          have e := Step.out_eq hs₀ (fun x' p' h => hret ⟨x', p', h⟩)
          have hm : s ∈ σ₀.out.dom := by
            rw [← e]; exact FMap.mem_dom_of_eq_some hout
          rw [hoe] at hm
          exact Finset.notMem_empty _ hm
  subst hσr₀

  have hO := hI.i1 p hpL
  obtain ⟨-, -, -, -, -, -, hr21, -⟩ := hO.real
  have hat' := hO.fwd
  have hR : RoundPool (Sum.map id τ) (p.2.θ • σ₀) p.2.l.2.1 := by
    rw [hσ₀, ← hr21]; exact hat'.round
  have hlt : p.2.l.2.1.pool.val (p.2.θ s) =
      some (Tree.ret (Sum.map id τ (p.2.θ • zz)), p.2.θ • rp) := by
    rw [hR.pool (p.2.θ s), Cfg.smul_pool, FMap.smul_val_of_some p.2.θ hσ₀p]
    show some (Tree.bind (p.2.θ • (Tree.ret zz : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)))
      (fun z => Tree.ret (Sum.map id τ z)), p.2.θ • rp) = _
    rw [Tree.smul_ret, Tree.ret_bind]
  obtain ⟨zl, hFl⟩ := hat'.fitL
  have hFl' : FitsAt sem p.2.l.2.1
      ((Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)).part
        p.2.l.2.2) zl := by
    rw [hat'.st]; exact hFl

  have hstl := Step.ret (M := M) (sem := sem) (g := (Env.lazyOf M sem (Env.roundEnv M sem E F) G
    (roundRs G c τ Jr) (roundF M sem E F)).part p.2.l.2.2) hlt
  have hstL : (sys M sem (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
      (roundF M sem E F))).step p.2.l
      (p.2.l.1 ∪ ∅ ∪ supp zl.1, (p.2.l.2.1.dropThr (p.2.θ s)).putOut (p.2.θ s)
        (Sum.map id τ (p.2.θ • zz)) (p.2.θ • rp), p.2.l.2.2) :=
    EStep.mk hFl' hstl (Finset.disjoint_empty_left _)
  have hF1 := fitsAt_doret hlt hFl'
  have hol : ((p.2.l.2.1.dropThr (p.2.θ s)).putOut (p.2.θ s)
      (Sum.map id τ (p.2.θ • zz)) (p.2.θ • rp)).out.val (p.2.θ s) =
      some (Sum.map id τ (p.2.θ • zz), p.2.θ • rp) := by
    simp [Cfg.putOut]
  obtain ⟨p3, g3, hp3, hg3⟩ := Cfg.cont_exists hF1.prod hol
  have hmv3 := Move.cont (sem := sem) hol hp3 hg3
  have hfit3 : Fits sem ((((p.2.l.2.1.dropThr (p.2.θ s)).putOut (p.2.θ s)
      (Sum.map id τ (p.2.θ • zz)) (p.2.θ • rp)).dropOut (p.2.θ s)).dropTok (p.2.θ s)) g3 :=
    ⟨zl, Cfg.bigJoin_cont hF1.prod hol hp3 hg3, hF1.agree, hF1.good,
      hF1.out.mono_right (proof_cg_out_cont _ _)⟩
  have htk : ((p.2.l.2.1.dropThr (p.2.θ s)).putOut (p.2.θ s)
      (Sum.map id τ (p.2.θ • zz)) (p.2.θ • rp)).tok.val (p.2.θ s) = p.2.θ • σ₀.tok.val s := by
    show p.2.l.2.1.tok.val (p.2.θ s) = _
    rw [hR.tok, ← Cfg.smul_tok_val]

  rw [MvLbl.smul_cont] at hlz
  cases hlz with
  | cont _ _ _ hy =>
  subst hy
  rw [Finset.disjoint_left]
  intro m hm hmf
  rw [H.fwd.tEq θ hat.fixG zz, proof_cg_given_cont] at hm
  have hθn : θ (θ⁻¹ m) = m := FinPerm.apply_inv_self θ m
  obtain ⟨sp, hsup, hpp, htsp, hosp, hnsp, hnD, hrun⟩ :=
    hI.i3 p hpL (θ⁻¹ m) (by rw [hθn]; exact hmf)
  have hdark : (sdDark M sem (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
      (roundF M sem E F)) (p.2.θ (θ⁻¹ m))).step (p.2.l, p.2.PL, p.2.PT)
      ((p.2.l.1 ∪ ∅ ∪ supp zl.1, (p.2.l.2.1.dropThr (p.2.θ s)).putOut (p.2.θ s)
        (Sum.map id τ (p.2.θ • zz)) (p.2.θ • rp), p.2.l.2.2), p.2.PL, p.2.PT) :=
    ⟨⟨hstL, fun _ => ⟨Or.inl, fun h => h.resolve_right fun h' => h' rfl⟩,
      fun _ => ⟨Or.inl, fun h => h.resolve_right fun h' => h' rfl⟩⟩,
      fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩
  have hrun' := Relation.ReflTransGen.tail hrun (Or.inl hdark)
  obtain ⟨hG, hSup, hJ⟩ := hI.startJ p hpL
  have hle := H.prem p.1.1.D p.1.1.x p.1.1.p (hI.sdG.trans hG) hSup hJ
  have hng := H.gc H.pe _ p.1.1.D p.1.1.D _ _ p.1.1.p p.1.1.T t p.1.1.o _ sp (p.2.θ (θ⁻¹ m))
    _ _ _ _ _ _ _ _ _ _ _ _ hle (Finset.Subset.refl _) hO.start (stopOk_empty _) hO.fit0 hsup
    hpp htsp hosp hnD hnsp hrun' TakeChain.nil hmv3 hfit3 trivial
  rw [htk, H.fwd.tEq p.2.θ hat'.fixG zz, proof_cg_given_cont, FinPerm.inv_apply_self] at hng
  exact hng hm

end

end SSA.V7f394f5c.SC.Pool
