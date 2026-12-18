module

public import Silmaril.SSA.Krishnaswami2cf150ea.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwdRun.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwd
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt.start SafeActs)
open _root_.SSA.V2cf150ea.SC.Pool (ValidRuns.rounds)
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

variable {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem UnifHypR.proof_rounds {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    (H : UnifHypR M sem J J' sd c c' τ) (n : ℕ) :
    UnifHypR M sem J J' sd (Tree.rounds c n) (Tree.rounds c' n) τ where
  hW := H.hW
  hM := H.hM
  hE := H.hE
  hI := H.hI
  hsem := H.hsem
  hJ := H.hJ
  hJ' := H.hJ'
  hcs := funSupports_rounds H.hcs n
  hcs' := funSupports_rounds H.hcs' n
  hτs := H.hτs
  hc := fun _ _ _ hsd ha hm =>
    SSA.V2cf150ea.SC.Pool.ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hc n hsd ha hm
  hc' := fun _ _ _ hsd ha hm =>
    SSA.V2cf150ea.SC.Pool.ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ' H.hcs' H.hc' n hsd ha hm
  hτJ := H.hτJ

theorem proof_sfw_tEq (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ) {G : Finset 𝔸}
    (hsdG : sd ⊆ G) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z : Y ⊕ A) :
    Sum.map id τ (π • z) = π • Sum.map id τ z := by
  cases z with
  | inl y => rfl
  | inr a =>
    show Sum.inr (τ (π • a)) = Sum.inr (π • τ a)
    rw [H.hτs π fun b hb => hπ b (hsdG hb)]

theorem proof_sfw_dEq (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ) {G : Finset 𝔸}
    (hsdG : sd ⊆ G) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z : Y ⊕ A) :
    Tree.go c (π • z) = π • Tree.go c z :=
  (H.hcs.resume π (fun b hb => hπ b (hsdG hb)) z).symm

theorem JrOf.proof_smul
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {G : Finset 𝔸} (hsdG : sd ⊆ G) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) {z : Y ⊕ A}
    {p : Part 𝔸 W Fml} (h : JrOf G (Machine.namesPost J₀) z p) :
    JrOf G (Machine.namesPost J₀) (π • z) (π • p) := by
  obtain ⟨D, -, hz⟩ := h
  refine ⟨G ∪ supp (𝔸 := 𝔸) (π • p), Finset.subset_union_left, ?_⟩
  cases z with
  | inl y => trivial
  | inr a =>
    have hz' : (a, p) ∈ J₀ ∧ supp (𝔸 := 𝔸) p ⊆ D := hz
    show (π • a, π • p) ∈ J₀ ∧ supp (𝔸 := 𝔸) (π • p) ⊆ G ∪ supp (𝔸 := 𝔸) (π • p)
    exact ⟨hJ₀ π (fun b hb => hπ b (hsdG hb)) a p hz'.1, Finset.subset_union_right⟩

theorem RsOf.proof_smul (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {G : Finset 𝔸} (hsdG : sd ⊆ G) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z' : Y ⊕ A')
    (p : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y)
    (h : RsOf G (Machine.namesPost J₀) c τ z' p u) :
    RsOf G (Machine.namesPost J₀) c τ (π • z') (π • p) (π • u) := by
  obtain ⟨z, ρ, hJ, hz', hρ, rfl⟩ := h
  have hπi : ∀ a ∈ G, π⁻¹ a = a := fun a ha => by
    conv_lhs => rw [← hπ a ha]
    exact FinPerm.inv_apply_self π a
  refine ⟨π • z, π * ρ * π⁻¹, JrOf.proof_smul hJ₀ hsdG π hπ hJ, ?_, ?_, ?_⟩
  · rw [proof_sfw_tEq H hsdG π hπ, hz']
  · intro a ha
    have hmem : π⁻¹ a ∈ G ∪ supp (𝔸 := 𝔸) z' ∪ supp (𝔸 := 𝔸) p := by
      simp only [Finset.mem_union] at ha ⊢
      rcases ha with (ha | ha) | ha
      · exact Or.inl (Or.inl (by rw [hπi a ha]; exact ha))
      · exact Or.inl (Or.inr (mem_supp_smul.1 ha))
      · exact Or.inr (mem_supp_smul.1 ha)
    rw [FinPerm.mul_apply, FinPerm.mul_apply, hρ _ hmem, FinPerm.apply_inv_self]
  · rw [proof_sfw_dEq H hsdG π hπ, ← mul_smul, ← mul_smul, mul_assoc, mul_assoc, inv_mul_cancel,
      mul_one]

theorem proof_fwdHyp_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {F : E.Q → Prop} (hsdG : sd ⊆ G) (hB : BackHyp M sem E own G)
    (hT : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    FwdHyp M sem E own G (RsOf G (Machine.namesPost J₀) c τ) F (Sum.map id τ)
      (Tree.go c) (JrOf G (Machine.namesPost J₀)) where
  back := hB
  tight := hT
  fEq := hFeq
  tEq := proof_sfw_tEq H hsdG
  dEq := proof_sfw_dEq H hsdG
  jEq := fun π hπ _ _ h => JrOf.proof_smul hJ₀ hsdG π hπ h
  res := fun z _ π hJ hπ => ⟨z, π, hJ, rfl, hπ, rfl⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] in
theorem proof_sfw_safeActs {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (h : ¬ LFault M sem D σ) : SafeActs M σ := by
  intro t k v κ p ht
  exact not_thrFault_step (sem := sem) (D := D) (o := σ.tok.val t)
    fun hf => h ⟨t, _, p, ht, hf⟩

theorem proof_stageFwdInfOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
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
      (own : W → Finset 𝔸) (G : Finset 𝔸),
      FwdRunOk M sem E own G (RsOf G (Machine.namesPost J₀) c τ) (fun _ => False)
        (JrOf G (Machine.namesPost J₀)) (Machine.namesPost J₀) J' sd
        (Tree.rounds c (m + 1)) (Tree.rounds c' (m + 1)) τ)
    (hsplit : StageSplitOk M sem J₀ J' sd c c' τ) (hreal : StageRealOk M sem J₀ J' sd c c' τ)
    (hcont : FwdContInlOk M sem τ (Tree.go c)) :
    StageFwdInfOk M sem J₀ J' sd c c' τ := by
  intro H hJ₀ hle E _ G hN hsdG hT D T t a p ot o hF hm ha hconf hinf
  obtain ⟨own, hB, hPE, hGC, hS3⟩ := hH E G hN hsdG hT
  obtain ⟨m, hrr⟩ := hsplit H E G hN hsdG hT D T t a p ot o hF hm ha hinf
  have hrl := hreal H E G (fun _ => False) hN hsdG hT (fun _ _ _ h => h) (fun _ => False)
    D T t a p ot o m hF hm ha
  have hk := sfwKeep_inf hrl hrr
  refine ⟨m + 1, ?_⟩
  have hsd : sd ⊆ D := hsdG.trans hF.gD
  have hgo : Tree.go (Tree.rounds c (m + 1)) = Tree.go c := Tree.go_rounds c m

  have hFH : FwdHyp M sem E own G (RsOf G (Machine.namesPost J₀) c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go (Tree.rounds c (m + 1))) (JrOf G (Machine.namesPost J₀)) := by
    rw [hgo]; exact proof_fwdHyp_stage H hJ₀ hsdG hB hT fun _ _ _ h => h
  have hS3' : ∀ (E' : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E'.Q] (G' : Finset 𝔸)
      (Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F' : E'.Q → Prop)
      (Jr' : Y ⊕ A → Part 𝔸 W Fml → Prop),
      FwdStepOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go (Tree.rounds c (m + 1))) Jr' ∧
      FwdMoveOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go (Tree.rounds c (m + 1))) Jr' := by
    rw [hgo]; exact hS3
  have hcont' : FwdContInlOk M sem τ (Tree.go (Tree.rounds c (m + 1))) := by
    rw [hgo]; exact hcont
  rw [← hgo] at hk
  obtain ⟨R, hat, hstart, hstep, hmove⟩ := hrun m E own G hFH hPE hGC hS3' (UnifHypR.proof_rounds H (m + 1))
    (fun D a p hsd ha hm => LeRet.rounds_unif_runs H hle (m + 1) hsd ha hm)
    (fun D z p hGD hz => ⟨D, hGD, hz⟩)

  have hNlib : (Env.liberal M sem E fun _ => False).Named G :=
    Env.Named.liberal H.hW H.hM H.hE H.hI H.hsem hN fun _ _ _ h => h
  have hLz : (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) fun _ => False).Named D :=
    (Env.Named.lazy H.hW H.hM H.hE H.hI H.hsem (RsOf.proof_smul H hJ₀ hsdG) hNlib
      (fun _ _ _ h => h) fun _ _ _ => rfl).mono hF.gD
  have hGo : (Env.goOn M sem E (fun _ => False) (Tree.go (Tree.rounds c (m + 1)))).Named D :=
    (Env.Named.resume H.hW H.hM H.hE H.hI H.hsem (sd := sd)
      (funSupports_rounds H.hcs (m + 1)).resume hsdG hNlib fun _ _ _ h => h).mono hF.gD

  have h0 := LFirst.fwd_start (UnifHypR.proof_rounds H (m + 1)) hLz hGo hsdG hF hm ha hconf hstart
  have hKl := (hat _ _ _ _ _ _ h0).knownL
  have hfit : Fits sem (Cfg.one T t (Tree.bind (Tree.rounds c (m + 1) a) (Tree.rmap τ)) p ot)
      (shown (LzSt.start S Y ((Env.liberal M sem E fun _ => False).part o) o D)) := by
    exact (hat _ _ _ _ _ _ h0).fitL

  have hV := H.valid_rounds_rmap (m + 1) hsd ha hm
  have hsafe : ∀ l, (sys M sem (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ)
      fun _ => False)).Reach
        (D, Cfg.one T t (Tree.bind (Tree.rounds c (m + 1) a) (Tree.rmap τ)) p ot,
          Sum.inl (LzSt.start S Y ((Env.liberal M sem E fun _ => False).part o) o D)) l →
      SafeActs M l.2.1 := by
    rintro ⟨D', σ', q'⟩ hr
    exact proof_sfw_safeActs (hV.runs _ D _ t T ot subset_rfl
      ⟨hLz, hF.start.id, hF.start.tbl, hF.start.part, hF.start.tok, hKl.state⟩ hF.stop hfit
      D' σ' q' hr).nofault

  have hlz := Sys.fut_false_iff.1 ((fwd_lazy_fut hat hstep hmove hcont' (fun _ _ _ h => h)
    (fun _ h => h.elim) hsafe h0 (Sys.fut_false_iff.2 hk)).mono (FQ' := fun _ => False)
    (fun _ h => h.2) fun _ _ h => h)

  have hle' := LeRet.rounds_unif_runs H hle (m + 1) hsd ha hm
  exact hle'.shows.infs (lazyGate M sem E G (Machine.namesPost J₀) c τ) D
    (Sum.inl (LzSt.start S Y ((Env.liberal M sem E fun _ => False).part o) o D), false) t T ot
    subset_rfl
    ⟨Env.Named.gate hLz fun _ _ _ h => h, hF.start.id, hF.start.tbl, hF.start.part,
      hF.start.tok, fun π hπ => Prod.ext (hKl.state π hπ) rfl⟩ hF.stop hfit hlz

end

end SSA.V76b54c82.SC.Pool
