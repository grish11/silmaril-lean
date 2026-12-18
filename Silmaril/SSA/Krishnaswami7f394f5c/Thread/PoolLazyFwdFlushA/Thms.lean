module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdFlushA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdW.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlushA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdFlushA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem ffl_release_parts {Q : Type u} (x y : LzSt 𝔸 S W Fml Y Q) {ℓ : 𝔸} {R : Fml}
    {p : Part 𝔸 W Fml} {c₀ : LCell Fml}
    (hlk : x.pool.lk.val ℓ = some (R, .free p)) (hℓP : ℓ ∉ x.priv)
    (hyl : y.pool.lk = x.pool.lk.erase ℓ) (hyP : y.priv = x.priv)
    (hJ : Join y.prod p x.prod) (hc : x.prod.2.2.1.val ℓ = some c₀) (hc0 : c₀.held = false)
    (hpP : Disjoint (tkn p) x.priv)
    (hfree : ∀ (a : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), x.pool.lk.val a = some (R', .free p') →
      a ∉ x.priv → ∀ c : LCell Fml, x.prod.2.2.1.val a = some c → c.held = false)
    (hpH : ∀ a : 𝔸, (p.2.2.1.val a).isSome → a ∉ x.priv → ∀ (R' : Fml) (p' : Part 𝔸 W Fml),
      x.pool.lk.val a = some (R', .free p') → (y.prod.2.2.1.val a).isSome) :
    ∃ (p₀ p₁ : Part 𝔸 W Fml) (cl : LCell Fml), cl.held = true ∧
      Join p₀ (cell W ℓ cl) (shown x) ∧ Join p p₁ p₀ ∧
      Join p₁ (cell W ℓ (cl.setHeld false)) (shown y) :=
  proof_ffl_release_parts x y hlk hℓP hyl hyP hJ hc hc0 hpP hfree hpH

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem ffl_step {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x))
    {ℓ : 𝔸} {R : Fml} {p : Part 𝔸 W Fml} (hlk : x.pool.lk.val ℓ = some (R, .free p))
    (hℓP : ℓ ∉ x.priv)
    (h1 : Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free))
    {ρ : 𝔸 → ℕ} (hρ : CpShR x.pool x.priv ((Env.liberal M sem E F).part x.env) ρ)
    (hmin : ∀ a : 𝔸, (p.2.2.1.val a).isSome → a ∉ x.priv → ∀ (R' : Fml) (p' : Part 𝔸 W Fml),
      x.pool.lk.val a = some (R', .free p') → ρ ℓ ≤ ρ a) :
    ∃ (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (l₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) false l₁ ∧
      LzStepTo M sem E G Rs F (θ • r.2.1).toTbl x₁.env.free x₁.seen (Dl, σl, Sum.inl x) l₁ ∧
      x₁.priv = x.priv ∧ x₁.env = x.env ∧ x.seen ⊆ x₁.seen ∧ x₁.pool.pool = x.pool.pool ∧
      (∀ m e, x₁.pool.lk.val m = some e → x.pool.lk.val m = some e) ∧ x₁.pool.th = x.pool.th ∧
      x₁.pool.lk.dom.card < x.pool.lk.dom.card ∧
      FwdAtW M sem E own G Rs F τz d θ pre gh x₁ r l₁ :=
  proof_ffl_step H hat hlk hℓP h1 hρ hmin

end

end SSA.V7f394f5c.SC.Pool
