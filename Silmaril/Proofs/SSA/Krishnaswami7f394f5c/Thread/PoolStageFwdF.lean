module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageDiv.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolStageFwd.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwdF
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt.start SafeActs lzOf)
open _root_.SSA.V76b54c82 (Tree.go_rounds)
open _root_.SSA.V76b54c82.SC.Pool (BackHyp FwdHyp JrOf LFirst.fwd_start RsOf RsOf.smul StageFwdOk
  StageRealOk StageSplitFutOk fwdHyp_stage lazyGateF sfwKeep_fut sfw_safeActs)
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn PEHyp)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.Named.lazy Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_stageFwdOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hH : ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      sd ⊆ G →
      (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
        E.move q B N l acc q' → N = B) →
      ∃ (own : W → Finset 𝔸), BackHyp M sem E own G ∧ PEHyp M sem own ∧
        GivenChainOk (X := Y ⊕ A') M sem (fun _ => ∅) own ∧
        ∀ (E' : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E'.Q] (G' : Finset 𝔸)
          (Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F' : E'.Q → Prop)
          (Jr' : Y ⊕ A → Part 𝔸 W Fml → Prop),
          FwdStepOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr' ∧
          FwdMoveOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr')
    (hrun : ∀ (m : ℕ) (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
      (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop),
      FwdRunOk M sem E own G (RsOf G (Machine.namesPost J₀) c τ) F
        (JrOf G (Machine.namesPost J₀)) (Machine.namesPost J₀) J' sd
        (Tree.rounds c (m + 1)) (Tree.rounds c' (m + 1)) τ)
    (hsplit : StageSplitFutOk M sem J₀ J' sd c c' τ) (hreal : StageRealOk M sem J₀ J' sd c c' τ)
    (hcont : FwdContInlOk M sem τ (Tree.go c)) :
    StageFwdOk M sem J₀ J' sd c c' τ := by
  intro H hJ₀ hle E _ G F hN hsdG hT hFeq hstuck D T t a p ot o hF hm ha hconf hfut
  obtain ⟨own, hB, hPE, hGC, hS3⟩ := hH E G hN hsdG hT
  obtain ⟨n₀, hrr⟩ := hsplit H E G F hN hsdG hT hFeq hstuck D T t a p ot o hF hm ha hfut
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrl := hreal H E G F hN hsdG hT hFeq (fun x => F x.2.2.env) D T t a p ot o m hF hm ha
  have hk := sfwKeep_fut hrl (hrr m (by omega))
  have hsd : sd ⊆ D := hsdG.trans hF.gD
  have hgo : Tree.go (Tree.rounds c (m + 1)) = Tree.go c := Tree.go_rounds c m

  have hFH : FwdHyp M sem E own G (RsOf G (Machine.namesPost J₀) c τ) F
      (Sum.map id τ) (Tree.go (Tree.rounds c (m + 1))) (JrOf G (Machine.namesPost J₀)) := by
    rw [hgo]; exact fwdHyp_stage H hJ₀ hsdG hB hT hFeq
  have hS3' : ∀ (E' : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E'.Q] (G' : Finset 𝔸)
      (Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F' : E'.Q → Prop)
      (Jr' : Y ⊕ A → Part 𝔸 W Fml → Prop),
      FwdStepOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go (Tree.rounds c (m + 1))) Jr' ∧
      FwdMoveOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go (Tree.rounds c (m + 1))) Jr' := by
    rw [hgo]; exact hS3
  have hcont' : FwdContInlOk M sem τ (Tree.go (Tree.rounds c (m + 1))) := by
    rw [hgo]; exact hcont
  rw [← hgo] at hk
  obtain ⟨R, hat, hstart, hstep, hmove⟩ := hrun m E own G F hFH hPE hGC hS3' (SSA.V76b54c82.SC.Pool.UnifHypR.rounds H (m + 1))
    (fun D a p hsd ha hm => LeRet.rounds_unif_runs H hle (m + 1) hsd ha hm)
    (fun D z p hGD hz => ⟨D, hGD, hz⟩)

  have hFlib : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q : LibSt 𝔸 S W Fml Y E.Q,
      F q.env → F (π • q).env := fun π hπ _ h => hFeq π hπ _ h
  have hNlib : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal H.hW H.hM H.hE H.hI H.hsem hN hFeq
  have hLz : (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) F).Named D :=
    (Env.Named.lazy H.hW H.hM H.hE H.hI H.hsem (RsOf.smul H hJ₀ hsdG) hNlib
      hFlib fun _ _ _ => rfl).mono hF.gD
  have hGo : (Env.goOn M sem E F (Tree.go (Tree.rounds c (m + 1)))).Named D :=
    (Env.Named.resume H.hW H.hM H.hE H.hI H.hsem (sd := sd)
      (funSupports_rounds H.hcs (m + 1)).resume hsdG hNlib hFlib).mono hF.gD

  have h0 := LFirst.fwd_start (SSA.V76b54c82.SC.Pool.UnifHypR.rounds H (m + 1)) hLz hGo hsdG hF hm ha hconf hstart
  have hKl := (hat _ _ _ _ _ _ h0).knownL
  have hfit : Fits sem (Cfg.one T t (Tree.bind (Tree.rounds c (m + 1) a) (Tree.rmap τ)) p ot)
      (shown (LzSt.start S Y ((Env.liberal M sem E F).part o) o D)) := by
    exact (hat _ _ _ _ _ _ h0).fitL

  have hV := H.valid_rounds_rmap (m + 1) hsd ha hm
  have hsafe : ∀ l, (sys M sem (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ)
      F)).Reach
        (D, Cfg.one T t (Tree.bind (Tree.rounds c (m + 1) a) (Tree.rmap τ)) p ot,
          Sum.inl (LzSt.start S Y ((Env.liberal M sem E F).part o) o D)) l →
      SafeActs M l.2.1 := by
    rintro ⟨D', σ', q'⟩ hr
    exact sfw_safeActs (hV.runs _ D _ t T ot subset_rfl
      ⟨hLz, hF.start.id, hF.start.tbl, hF.start.part, hF.start.tok, hKl.state⟩ hF.stop hfit
      D' σ' q' hr).nofault

  have hlz := fwd_lazy_fut hat hstep hmove hcont' hFeq hstuck hsafe h0 hk

  have hle' := LeRet.rounds_unif_runs H hle (m + 1) hsd ha hm
  have hok : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) →
      ∀ q : (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) F).Q,
        F (lzOf q).env.env → F (lzOf (π • q)).env.env := by
    intro π hπ q hq
    rcases q with x | ⟨x, g⟩
    · exact hFeq π (fun a ha => hπ a (hF.gD ha)) _ hq
    · exact hFeq π (fun a ha => hπ a (hF.gD ha)) _ hq
  exact SSA.V76b54c82.SC.Pool.ShowsLeS.fut hle'.shows (E := lazyGateF M sem E G F (Machine.namesPost J₀) c τ)
    (q := (Sum.inl (LzSt.start S Y ((Env.liberal M sem E F).part o) o D), false)) subset_rfl
    ⟨Env.Named.gate hLz hok, hF.start.id, hF.start.tbl, hF.start.part,
      hF.start.tok, fun π hπ => Prod.ext (hKl.state π hπ) rfl⟩ hF.stop hfit
    (fun q => (∃ x, q.1 = Sum.inl x) ∧ F (lzOf q.1).env.env)
    (fun q => (lzOf q.1).pool.AtBot ∨ (lzOf q.1).env.pool.AtBot) hlz

end

end SSA.V7f394f5c.SC.Pool
