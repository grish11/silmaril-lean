module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetA.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRetA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool.RetA

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {X : Type u}

theorem cfgExt {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X : Type u}
    {σ τ : Cfg 𝔸 S W Fml X} (h1 : σ.toTbl = τ.toTbl) (h2 : σ.pool.val = τ.pool.val)
    (h3 : σ.tok.val = τ.tok.val) (h4 : σ.out = τ.out) (h5 : σ.rest = τ.rest) : σ = τ :=
  proof_cfgExt h1 h2 h3 h4 h5

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {X : Type u}

variable {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}

theorem unret_setThr {τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (hs : s ≠ t)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (q : Part 𝔸 W Fml) :
    unret (τ.setThr s c q) t x p = (unret τ t x p).setThr s c q :=
  proof_unret_setThr hs c q

theorem unret_dropThr {τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (hs : s ≠ t) :
    unret (τ.dropThr s) t x p = (unret τ t x p).dropThr s :=
  proof_unret_dropThr hs

theorem unret_putOut {τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (hs : s ≠ t) (y : X) (q : Part 𝔸 W Fml) :
    unret (τ.putOut s y q) t x p = (unret τ t x p).putOut s y q :=
  proof_unret_putOut hs y q

theorem unret_withTbl {τ : Cfg 𝔸 S W Fml X} (T : Tbl 𝔸 W Fml) :
    unret (τ.withTbl T) t x p = (unret τ t x p).withTbl T :=
  proof_unret_withTbl T

theorem unret_setTok {τ : Cfg 𝔸 S W Fml X} (a : 𝔸) (Q : Fml) :
    unret (τ.setTok a Q) t x p = (unret τ t x p).setTok a Q :=
  proof_unret_setTok a Q

theorem unret_dropTok {τ : Cfg 𝔸 S W Fml X} (a : 𝔸) :
    unret (τ.dropTok a) t x p = (unret τ t x p).dropTok a :=
  proof_unret_dropTok a

theorem unret_setRest {τ : Cfg 𝔸 S W Fml X} (r : Part 𝔸 W Fml) :
    unret (τ.setRest r) t x p = (unret τ t x p).setRest r :=
  proof_unret_setRest r

theorem unret_pool_ne {τ : Cfg 𝔸 S W Fml X} {s : 𝔸} (hs : s ≠ t) :
    (unret τ t x p).pool.val s = τ.pool.val s :=
  proof_unret_pool_ne hs

theorem unret_pool_self (τ : Cfg 𝔸 S W Fml X) :
    (unret τ t x p).pool.val t = some (Tree.ret x, p) :=
  proof_unret_pool_self τ

theorem unret_slots (τ : Cfg 𝔸 S W Fml X) :
    (unret τ t x p).slots = insert (Slot.thr t) (τ.slots.erase (Slot.out t)) :=
  proof_unret_slots τ

theorem ret_unret {τ : Cfg 𝔸 S W Fml X} (hp : τ.pool.val t = none)
    (ho : τ.out.val t = some (x, p)) : ((unret τ t x p).dropThr t).putOut t x p = τ :=
  proof_ret_unret hp ho

theorem unret_ret {σ : Cfg 𝔸 S W Fml X} (hp : σ.pool.val t = some (Tree.ret x, p))
    (ho : σ.out.val t = none) : unret ((σ.dropThr t).putOut t x p) t x p = σ :=
  proof_unret_ret hp ho

theorem bigJoin_unret {τ : Cfg 𝔸 S W Fml X} {g e : Part 𝔸 W Fml} {I : Finset (Slot 𝔸)}
    (ho : τ.out.val t = some (x, p)) (hI : Slot.out t ∈ I) (hI' : Slot.thr t ∉ I)
    (h : BigJoin (τ.part g) I e) :
    BigJoin ((unret τ t x p).part g) (insert (Slot.thr t) (I.erase (Slot.out t))) e :=
  proof_bigJoin_unret ho hI hI' h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {X : Type u}

variable {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}

variable [Nominal 𝔸 X] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem step_unret {ρ ρ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem ρ g s B N ρ') (hp : ρ.pool.val t = none) (ho : ρ.out.val t = some (x, p)) :
    Step M sem (unret ρ t x p) g s B N (unret ρ' t x p) ∧ ρ'.pool.val t = none ∧
      ρ'.out.val t = some (x, p) :=
  proof_step_unret h hp ho

end

end SSA.V76b54c82.SC.Pool.RetA

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

open RetA in
theorem retStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (X : Type u)
    [Nominal 𝔸 X] : RetStepOk M sem X :=
  proof_retStepOk M sem X

end

end SSA.V76b54c82.SC.Pool
