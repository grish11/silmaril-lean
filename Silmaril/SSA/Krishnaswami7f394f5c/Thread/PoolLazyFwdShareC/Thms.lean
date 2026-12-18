module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareA.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareC

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem shC_fork {σ σ' : Cfg 𝔸 S W Fml X} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    (hpr : priv ⊆ priv')
    {s a : 𝔸} {c c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X}
    {p pc pp pp' hd : Part 𝔸 W Fml} {e : Fml × ThrE (Part 𝔸 W Fml)}
    (hs : σ.pool.val s = some (c, p)) (hsplit : Join pc pp p) (hj : Join pp hd pp')
    (hap : a ∉ σ.pool.dom) (hat : a ∉ σ.th.dom)
    (hpool : σ'.pool = (σ.pool.insert a (c₁, pc)).insert s (c₂, pp'))
    (hlk : σ'.lk = σ.lk) (hth : σ'.th = σ.th.insert a e) (hout : σ'.out = σ.out)
    (hrest : σ'.rest = σ.rest) :
    ShClause σ' priv' g' :=
  proof_shC_fork g' h hpr hs hsplit hj hap hat hpool hlk hth hout hrest

theorem shC_newlock {σ σ' : Cfg 𝔸 S W Fml X} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    (hpr : priv ⊆ priv') {s n : 𝔸} (hn : n ∈ priv') {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p₀ p' r k : Part 𝔸 W Fml} {R : Fml}
    (hs : σ.pool.val s = some (c, p)) (hj1 : Join r p₀ p) (hj2 : Join p₀ k p')
    (hnl : σ.lk.val n = none)
    (hpool : σ'.pool = σ.pool.insert s (c', p'))
    (hlk : σ'.lk = σ.lk.insert n (R, .free r)) (hth : σ'.th = σ.th) (hout : σ'.out = σ.out)
    (hrest : σ'.rest = σ.rest) :
    ShClause σ' priv' g' :=
  proof_shC_newlock g' h hpr hn hs hj1 hj2 hnl hpool hlk hth hout hrest

theorem shC_release {σ σ' : Cfg 𝔸 S W Fml X} {priv priv' : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    (hpr : priv ⊆ priv') {s n : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p₀ p₁ p' r : Part 𝔸 W Fml} {cl cl' : LCell Fml} {R : Fml}
    (hs : σ.pool.val s = some (c, p)) (hj : Join p₀ (cell W n cl) p) (hj0 : Join r p₁ p₀)
    (hj1 : Join p₁ (cell W n cl') p')
    (hnh : ∀ e, σ.lk.val n = some e → e.2.isHeld = true)
    (hpool : σ'.pool = σ.pool.insert s (c', p'))
    (hlkn : σ'.lk.val n = some (R, .free r)) (hlk : ∀ m, m ≠ n → σ'.lk.val m = σ.lk.val m)
    (hth : σ'.th = σ.th) (hout : σ'.out = σ.out) (hrest : σ'.rest = σ.rest) :
    ShClause σ' priv' g' :=
  proof_shC_release g' h hpr hs hj hj0 hj1 hnh hpool hlkn hlk hth hout hrest

theorem shC_setThr_free {σ : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸} {g : Part 𝔸 W Fml}
    (g' : Part 𝔸 W Fml) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : ShClause σ priv g)
    (hp : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ priv →
      ((σ.part g (.thr t)).2.2.1.val ℓ).isSome → (p.2.2.1.val ℓ).isSome) :
    ShClause (σ.setThr t c p) priv g' :=
  proof_shC_setThr_free g' h hp

theorem shC_stop {σ σ' : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q Q₀ : Fml}
    (ht : σ.pool.val t = some (c, p)) (hth0 : σ.th.val t = some (Q₀, .running))
    (hpool : σ'.pool = σ.pool.erase t) (hlk : σ'.lk = σ.lk)
    (hth : σ'.th = σ.th.insert t (Q, .stopped p)) (hout : σ'.out = σ.out)
    (hrest : σ'.rest = σ.rest) :
    ShClause σ' priv g' :=
  proof_shC_stop g' h ht hth0 hpool hlk hth hout hrest

theorem shC_stopRest {σ σ' : Cfg 𝔸 S W Fml X} {priv : Finset 𝔸}
    {g : Part 𝔸 W Fml} (g' : Part 𝔸 W Fml)
    (h : ShClause σ priv g)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p r' : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hr : Join p σ.rest r')
    (hpool : σ'.pool = σ.pool.erase t) (hlk : σ'.lk = σ.lk)
    (hth : σ'.th = σ.th) (hout : σ'.out = σ.out) (hrest : σ'.rest = r') :
    ShClause σ' priv g' :=
  proof_shC_stopRest g' h ht hr hpool hlk hth hout hrest

end

end SSA.V7f394f5c.SC.Pool
