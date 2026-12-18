module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvMakeA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvMakeA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LbThr LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {own : W → Finset 𝔸} {G : Finset 𝔸}

theorem fmk_supports_noFree {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {o : LibSt 𝔸 S W Fml Y Q} (h : Supports (↑s : Set 𝔸) o) :
    Supports (↑s : Set 𝔸) (⟨o.pool, o.prod, o.env, ∅, o.priv⟩ : LibSt 𝔸 S W Fml Y Q) :=
  proof_fmk_supports_noFree h

theorem fmk_core (H : BackHyp M sem E own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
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
    BackInv sem own G gh D σ (SSA.Vc314fd3e.SC.Pool.LzSt.noFree y) ((Env.liberal M sem E F).part y.env)
      (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty →
    g.2 = (shown y).2 → g₁.2 = (shown x₁).2 →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁)
      ((Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) :=
  proof_fmk_core H hl hm hok hprod hkeep hlib hfree hpriv hthr hids htbl hsup hmade hold htf hpf hseenF hwF hkf
    hthrF hlkF hthF

theorem backInv_env_make (H : BackHyp M sem E own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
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
    BackInv sem own G gh D σ (SSA.Vc314fd3e.SC.Pool.LzSt.noFree y) ((Env.liberal M sem E F).part y.env)
      (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty →
    g.2 = (shown y).2 → g₁.2 = (shown x₁).2 →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ (SSA.Vc314fd3e.SC.Pool.LzSt.noFree x₁)
      ((Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) :=
  proof_backInv_env_make H hl hlb hok hprod hkeep htf hpf hseenF hwF hkf hthrF hlkF hthF

end

end SSA.V76b54c82.SC.Pool
