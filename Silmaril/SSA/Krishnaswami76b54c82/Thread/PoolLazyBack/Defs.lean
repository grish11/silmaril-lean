module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBack
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt TokSame)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt SafeActs bdPerm lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl PrAt Proph)
open _root_.SSA.V4648594c.SC.Pool (BkGh BkStep)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv BackInvAt Env.lazyOf ShownAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Merge the old pool with threads resumed through the tree continuation `dz`. -/
structure BackLib {Q : Type u} (dz : Z → Tree (thrSigF 𝔸 Fml S).R Y) (U Pc D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z)
    (o : LibSt 𝔸 S W Fml Y Q) (gE : Part 𝔸 W Fml) (x' : LibSt 𝔸 S W Fml Y Q) : Prop where
  pool : ∀ a, x'.pool.pool.val a = (o.pool.pool.val a).orElse fun _ =>
    (σ.pool.val a).map fun e => (Tree.bind e.1 dz, e.2)
  tok : ∀ a, x'.pool.tok.val a = (o.pool.tok.val a).orElse fun _ => σ.tok.val a
  out : x'.pool.out = o.pool.out
  rest : Join o.pool.rest σ.rest x'.pool.rest
  lk : ∀ ℓ, x'.pool.lk.val ℓ = if ℓ ∈ Pc then σ.lk.val ℓ else o.pool.lk.val ℓ
  th : ∀ a, x'.pool.th.val a = if a ∈ Pc then σ.th.val a else o.pool.th.val a
  prod : BigJoin (x'.pool.part gE) x'.pool.slots x'.prod
  env : x'.env = o.env
  free : o.free ⊆ x'.free ∧ x'.free ⊆ o.free ∪ (U \ D) ∧ U \ D ⊆ x'.free
  priv : x'.priv = o.priv ∪ Pc

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

def LzBackT (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (dz : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (bs : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q) : Prop :=
  ∃ pre : List (𝔸 × 𝔸), bs = pre ++ x.bound ∧ Proph pre x ∧
    BackPool (bdPerm pre) σ x σ' ∧ BackTbl (bdPerm pre) gh.Pc σ x σ' ∧
    BackLib dz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x' ∧
    (∀ h z : W, Join h g.1 z → ∃ z', Join h (bdPerm pre • x.prod.1) z') ∧
    D' ⊆ D ∪ (bs.map Prod.snd).toFinset ∧
    Fits sem σ' ((Env.liberal M sem E F).part x')

def LzBack (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (dz : Z → Tree (thrSigF 𝔸 Fml S).R Y) (own : W → Finset 𝔸)
      (G : Finset 𝔸)
    (bs : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q) : Prop :=
  ∃ pre : List (𝔸 × 𝔸), bs = pre ++ x.bound ∧ Proph pre x ∧
    BackPool (bdPerm pre) σ x σ' ∧ BackTbl (bdPerm pre) gh.Pc σ x σ' ∧
    BackLib dz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x' ∧
    BackInv sem own G gh D σ x ((Env.liberal M sem E F).part x.env) (E.part x.env.env) ∧
    (∀ h z : W, Join h g.1 z → ∃ z', Join h (bdPerm pre • x.prod.1) z') ∧
    D' ⊆ D ∪ (bs.map Prod.snd).toFinset ∧
    Fits sem σ' ((Env.liberal M sem E F).part x')

/-- Model and observer hypotheses independent of the old result map. -/
structure BackHyp (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) : Prop where
  w1 : NomSepAlg.W1 𝔸 W
  pers : ∀ a, M.PersAct a
  loc : ∀ a, M.LocalAct a
  noInv : M.NoInvent
  equiv : M.Equivariant
  semEq : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  valSwap : ValSwap own
  ownEq : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding
  ownSupp : ∀ h : W, own h ⊆ supp h
  ownSub : ∀ a b c : W, Join a b c → own a ⊆ own c
  ownJoin : ∀ a b c : W, Join a b c → own c ⊆ own a ∪ own b
  ownAct : ∀ (a : S.Act) (w : W) (B : Finset 𝔸) (b : S.Ret a.kind) (w' : W),
    M.ActStep a w B b w' → own w' ⊆ own w ∪ B
  tokNamed : TokNamed sem
  tokSame : TokSame sem
  named : E.Named G

def BackStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (dz : Z → Tree (thrSigF 𝔸 Fml S).R Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs F).Q) (gh : BkGh 𝔸)
    (v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F dz bs gh D σ ((Env.lazyOf M sem E G Rs F).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs F ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs F) D σ q →
    ShownAt M sem E G Rs F q →
    BkStep M sem (Env.lazyOf M sem E G Rs F) ((D, σ, q), gh) v →
    SafeActs M σ → σ.out = FMap.empty → v.1.2.1.out = FMap.empty → PrAt bs (lzOf v.1.2.2) →
    BackInvAt M sem E own G Rs F v →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F dz bs v.2 v.1.1 v.1.2.1 ((Env.lazyOf M sem E G Rs F).part v.1.2.2)
        (lzOf v.1.2.2) D'' σ'' x'' ∧
      ∀ acc : Bool, (acc = true → F x'.env) →
        (sys M sem (Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x'')

def BackMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (dz : Z → Tree (thrSigF 𝔸 Fml S).R Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) (bs : List (𝔸 × 𝔸)) : Prop :=
  ∀ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (q : (Env.lazyOf M sem E G Rs F).Q) (gh : BkGh 𝔸)
    (acc : Bool) (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q)
    (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F dz bs gh D σ ((Env.lazyOf M sem E G Rs F).part q) (lzOf q) D' σ' x' →
    BackInvAt M sem E own G Rs F ((D, σ, q), gh) →
    Known (Env.lazyOf M sem E G Rs F) D σ q →
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (D, σ, q) acc v →
    σ.out = FMap.empty → v.2.1.out = FMap.empty → PrAt bs (lzOf v.2.2) →
    BackInvAt M sem E own G Rs F (v, gh) → ShownAt M sem E G Rs F v.2.2 →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F dz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
        (lzOf v.2.2) D'' σ'' x'' ∧
      ((acc = false ∧ (D'', σ'', x'') = (D', σ', x')) ∨
        ((sys M sem (Env.liberal M sem E F)).step (D', σ', x') (D'', σ'', x'') ∧
          (acc = true → F (lzOf q).env.env)) ∨
        (sys M sem (Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x''))

end

end SSA.V76b54c82.SC.Pool
