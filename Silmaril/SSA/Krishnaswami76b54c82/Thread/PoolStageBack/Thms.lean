module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageAbsorb.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBack.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStagePrefix.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageBack

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageBack
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start)
open _root_.SSA.Vc314fd3e.SC.Pool (PreOut)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzThr)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)
open _root_.SSA.Ve4af7af9.SC.Pool (LibJoinF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem bk_cont_known {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')} {g z₀ : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn B : Finset 𝔸} {s : 𝔸} {z : Y ⊕ A'} {r : Part 𝔸 W Fml}
    {tk : Option Fml} {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (hF : FitsAt sem σ g z₀)
    (hm : LzThr M sem (Env.liberal M sem E F) G Rs (LzSt.start S Y g o sn) B B
      (.cont s z r tk) x₁)
    (hmv : Move sem σ g (.cont s z r tk) σ' (shown x₁)) (hfit : Fits sem σ' (shown x₁))
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z₀.1)) :
    Known (Env.lazyOf M sem E G Rs F) (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1) σ'
      (Sum.inl x₁) :=
  proof_bk_cont_known hP hF hm hmv hfit hd

theorem bk_libJoinF_marked (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) {π : FinPerm 𝔸}
    {v m₁ m₂ v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m : Cfg 𝔸 S W Fml Y}
    (h : LibJoinF M sem E G π v u m)
    (hr₁ : (sys M sem (Env.liberal M sem E fun _ => False)).Reach v m₁)
    (hm : (sys M sem (Env.liberal M sem E fun _ => False)).move m₁ true m₂)
    (hr₂ : (sys M sem (Env.liberal M sem E fun _ => False)).Reach m₂ v') :
    ∃ (ua ub u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (π' : FinPerm 𝔸) (m' : Cfg 𝔸 S W Fml Y),
      (sys M sem E).Reach u ua ∧ (sys M sem E).move ua true ub ∧ (sys M sem E).Reach ub u' ∧
      LibJoinF M sem E G π' v' u' m' :=
  proof_bk_libJoinF_marked hW hE hI hM hL hsem hTok hN h hr₁ hm hr₂

theorem bk_rsOf_smul {J₀ : Set (A × Part 𝔸 W Fml)} {sd G : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hτs : FunSupports (↑sd : Set 𝔸) τ) (hsdG : sd ⊆ G)
    (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z' : Y ⊕ A') (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : RsOf G (Machine.namesPost J₀) c τ z' r u) :
    RsOf G (Machine.namesPost J₀) c τ (π • z') (π • r) (π • u) :=
  proof_bk_rsOf_smul hJ₀ hcs hτs hsdG π hπ z' r u h

theorem bk_lazyOf_named {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hsdG : sd ⊆ G)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (Env.lazyOf M sem E G (RsOf G (Machine.namesPost J₀) c τ) F).Named G :=
  proof_bk_lazyOf_named H hJ₀ hN hsdG hFeq

theorem bk_preStart {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hsdG : sd ⊆ G)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
      {a : A} {p : Part 𝔸 W Fml}
    {ot : Option Fml} {o : LibSt 𝔸 S W Fml Y E.Q} (n : ℕ)
    (hF : LFirst M sem E F G D T t p ot o)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hconf : ∃ s₀ : Finset 𝔸,
      Supports (↑s₀ : Set 𝔸) (Cfg.one T t (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') p ot) ∧
      Disjoint s₀ o.free) :
    PreStart M sem E G (RsOf G (Machine.namesPost J₀) c τ) F D
        (Cfg.one T t (Tree.rounds c' n (τ a)) p ot) ((Env.liberal M sem E F).part o) o D ∧
      PreOut (Cfg.one T t (Tree.rounds c' n (τ a)) p ot : Cfg 𝔸 S W Fml (Y ⊕ A')) o :=
  proof_bk_preStart H hJ₀ hN hsdG hFeq n hF ha hconf

theorem stageBackInfOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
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
    StageBackInfOk M sem J₀ J' sd c c' τ :=
  proof_stageBackInfOk_of hL hTok hBH hlink habs hout hsafe

end

end SSA.V76b54c82.SC.Pool
