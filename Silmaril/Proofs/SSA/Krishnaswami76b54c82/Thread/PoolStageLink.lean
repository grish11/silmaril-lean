module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreKeep.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStage.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Defs
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms
public import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageLink
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LeRet.unif_infs_split LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs bdPerm)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V6807f849.SC.Pool (LibOk)
open _root_.SSA.Ve2a996fe.SC.Pool (BackStart Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Ve4af7af9.SC.Pool (libJoinF_inf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_stageInfOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hFw : StageFwdInfOk M sem J₀ J' sd c c' τ) (hBk : StageBackInfOk M sem J₀ J' sd c c' τ) :
    StageInfOk M sem J₀ J' sd c c' τ := by
  intro H hJ₀ hle E _ G hN hsdG hT s D T t a p ot o hB hi
  have hF := hB.first
  have hsd : sd ⊆ D := hsdG.trans hF.gD
  rcases LeRet.unif_infs_split H hle hsd hB.sup hB.mem subset_rfl hF.start
      (fits_one_iff.1 hF.fit) hi with h | h
  · obtain ⟨π, m, hj⟩ := hB.link
    exact Or.inl (libJoinF_inf H.hW H.hE H.hI H.hM hL H.hsem hTok hN hj h)
  · obtain ⟨n, hn⟩ := hFw H hJ₀ hle E G hN hsdG hT D T t a p ot o hF hB.mem hB.sup hB.conf h
    exact hBk H hJ₀ hle E G hN hsdG hT s D T t a p ot o n hB hn

theorem proof_inf_more {X : Type u} [Nominal 𝔸 X] {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
    (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q) (j : Finset 𝔸)
    (hi : (sys M sem E).Inf (D, σ, q)) : (sys M sem E).Inf (D ∪ j, σ, q) := by
  refine (more_sim (M := M) hW hE hsem hK.env j).inf (u := (D, σ, q)) ?_ hi
  refine ⟨subset_rfl, hK, 1, fun _ _ => rfl, ?_⟩
  have hD : D.map (1 : FinPerm 𝔸).toEmbedding = D := by
    ext x
    simp [Finset.mem_map]
  rw [hD, one_smul, one_smul]

theorem proof_back_inf_start_ok {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hS : BackStart M sem E own G Rs (fun _ => False) D σ x)
    (hlo : Disjoint σ.pool.dom x.env.pool.out.dom)
    (hInf : (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Inf (D, σ, Sum.inl x))
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1) :
    ∃ (bs : List (𝔸 × 𝔸)) (x' : LibSt 𝔸 S W Fml Y E.Q),
      PrAt bs x ∧
      LzBackT M sem E (fun _ => False) dz bs ⟨∅⟩ D σ (shown x) x (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      Known (Env.liberal M sem E fun _ => False) (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      LibOk E G x' ∧
      (sys M sem (Env.liberal M sem E fun _ => False)).Inf
        (D ∪ (bs.map Prod.snd).toFinset, (bdPerm bs • x.pool).withTbl σ.toTbl, x') := by
  obtain ⟨bs, hpr, hall⟩ := back_inf H hdz hInf hout hsafe hS.known (BackStart.inv H hS)
  obtain ⟨x', hB, hK, hfree, hok⟩ :=
    BackStart.target_ok (hS := hS) H hdz (fun _ _ _ h => h) (hout _ (Sys.Reach.refl _)) hlo hpr
  exact ⟨bs, x', hpr, hB, hK, hfree, hok, hall _ _ x' hB⟩

end

end SSA.V76b54c82.SC.Pool
