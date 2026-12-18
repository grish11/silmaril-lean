module

public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackShared.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackCase.Defs
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackInvThr

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackInvThr
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt OwnKind)
open _root_.SSA.V30ccd958.SC.Pool (BackInvRestAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem backInv_thr_out (H : BackHyp M sem E own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hbs : BStep M sem y.pool s B N l₀ σ₂') (hmade : l₀.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀ = .node (.release ℓ r) → y.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀ = .node (.stop a p) → stripTok y.priv p = p)
    (hprod : BigJoin (σ₂'.part ((Env.liberal M sem E F).part y.env)) σ₂'.slots g₁')
    (hhid : Disjoint l.names y.env.free) :
    BackInvRestAt M sem E own G F gh D σ g z y B N l σ₁ g₁
      (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound, y.seen ∪ B ∪ l.names, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) :=
  proof_backInv_thr_out H hl hbs hmade hrel hstp hprod hhid

theorem backInv_thr_own (H : BackHyp M sem E own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸}
    (hkind : OwnKind y.pool y.priv s T₁ k₀)
    (hst : Step M sem (y.pool.withTbl T₁) ((Env.liberal M sem E F).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((Env.liberal M sem E F).part y.env)) (σ₂'.setRest r').slots g₁')
    (hshown : (shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = (shown y).2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁) :
    BackInvRestAt M sem E own G F gh D σ g z y B N (.quiet : MvLbl 𝔸 W Fml Z) σ₁ g₁
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) :=
  proof_backInv_thr_own H hkind hst hna hj hjk hprod hshown hsup

end

end SSA.V76b54c82.SC.Pool
