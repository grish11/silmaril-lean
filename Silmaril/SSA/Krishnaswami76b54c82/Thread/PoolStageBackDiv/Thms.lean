module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBackFut.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBackPf.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageDiv.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageBackDiv

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageBackDiv
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve4af7af9.SC.Pool (LibJoinF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

theorem merge_reach_stepped (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} (F : E.Q → Prop) {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {ot : Option Fml} {q : E.Q}
    (htD : t ∈ D) (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) (E.part q))
    {v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (E.resume M sem d F).Q}
    (hr : (sys M sem (E.resume M sem d F)).Reach
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), E.part q, q)) v₁)
    {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml} (ho : v₁.2.1.out.val s = some (z, r))
    (hC : C ≠ Tree.ret z) :
    ∃ ua ub u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
      (sys M sem E).Reach (D, Cfg.one T t (Tree.bind C d) p ot, q) ua ∧
      (sys M sem E).step ua ub ∧ (sys M sem E).Reach ub u₁ ∧ BRel sem E d v₁ u₁ :=
  proof_merge_reach_stepped hW hM F htD hF hr ho hC

theorem libJoinF_reach_stepped (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v m₁ m₂ v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m : Cfg 𝔸 S W Fml Y}
    (h : LibJoinF M sem E G π v u m)
    (hr₁ : (sys M sem (Env.liberal M sem E F)).Reach v m₁)
    (hs : (sys M sem (Env.liberal M sem E F)).step m₁ m₂)
    (hr₂ : (sys M sem (Env.liberal M sem E F)).Reach m₂ v') :
    ∃ (ua ub u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (π' : FinPerm 𝔸) (m' : Cfg 𝔸 S W Fml Y),
      (sys M sem E).Reach u ua ∧ (sys M sem E).step ua ub ∧ (sys M sem E).Reach ub u' ∧
      LibJoinF M sem E G π' v' u' m' :=
  proof_libJoinF_reach_stepped hW hE hI hM hL hsem hTok hN F h hr₁ hs hr₂

theorem merge_fut (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q') {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml} {ot : Option Fml} {o : LibSt 𝔸 S W Fml Y E.Q} (htD : t ∈ D)
    (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) ((Env.liberal M sem E F).part o))
    (h : (Sys.Fut (sys M sem (Env.goOn M sem E F d))) (goFQ₀ F) goBQ₀
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), (Env.liberal M sem E F).part o, o))) :
    (Sys.Fut (sys M sem (Env.liberal M sem E F))) (libFQ F) libBQ (D, Cfg.one T t (Tree.bind C d) p ot, o) :=
  proof_merge_fut hW hM hstuck hmk htD hF h

theorem stageBackDivOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hBH : ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      sd ⊆ G →
      (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
        E.move q B N l acc q' → N = B) →
      ∃ (own : W → Finset 𝔸), BackHyp M sem E own G)
    (hlink : LinkOk M sem J₀ J' sd c c' τ) (habs : AbsorbOk M sem J₀ J' sd c c' τ)
    (hout : BackOutOk M sem J₀ J' sd c c' τ) (hsafe : BackSafeOk M sem J₀ J' sd c c' τ) :
    StageBackDivOk M sem J₀ J' sd c c' τ :=
  proof_stageBackDivOk_of hL hTok hBH hlink habs hout hsafe

theorem stageBackDivOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hBH : ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      sd ⊆ G →
      (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
        E.move q B N l acc q' → N = B) →
      ∃ (own : W → Finset 𝔸), BackHyp M sem E own G) :
    StageBackDivOk M sem J₀ J' sd c c' τ :=
  proof_stageBackDivOk hL hTok hBH

end

end SSA.V76b54c82.SC.Pool
