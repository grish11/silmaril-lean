module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwd
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt LzSt.start SafeActs bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl Proph)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp PreLink PreStart)
open _root_.SSA.V79f482db.SC.Pool (CopyKept)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree LzSt.noFree RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- A finite path through free lock cells ending in a release that mentions a dark name. -/
inductive CpReason (lk : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml))) (P dark : Finset 𝔸) : 𝔸 → Prop
  | name {ℓ : 𝔸} {R : Fml} {p : Part 𝔸 W Fml} : lk.val ℓ = some (R, .free p) → ℓ ∉ P →
      ¬ Disjoint (Lbl.release ℓ p : SSA.Pool.Lbl 𝔸 W Fml).names dark → CpReason lk P dark ℓ
  | cell {ℓ ℓ' : 𝔸} {R : Fml} {p : Part 𝔸 W Fml} : lk.val ℓ = some (R, .free p) → ℓ ∉ P →
      ℓ' ∈ p.2.2.1.dom → CpReason lk P dark ℓ' → CpReason lk P dark ℓ

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {X : Type u}

def CpRk (σ : Cfg 𝔸 S W Fml X) (P : Finset 𝔸) (ρ : 𝔸 → ℕ) (ℓ : 𝔸) (i : Slot 𝔸) : Prop :=
  ∀ (ℓ' : 𝔸) (R' : Fml) (r' : Part 𝔸 W Fml), i = Slot.lock ℓ' →
    σ.lk.val ℓ' = some (R', .free r') → ℓ' ∉ P → ρ ℓ < ρ ℓ'

def CpShR (σ : Cfg 𝔸 S W Fml X) (P : Finset 𝔸) (g : Part 𝔸 W Fml) (ρ : 𝔸 → ℕ) : Prop :=
  ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
    ∃ i ∈ σ.slots, i ≠ Slot.env ∧ CpRk σ P ρ ℓ i ∧ ((σ.part g i).2.2.1.val ℓ).isSome

/-- One natural-valued rank witnesses every required share in this configuration. -/
def ShClause (σ : Cfg 𝔸 S W Fml X) (P : Finset 𝔸) (g : Part 𝔸 W Fml) : Prop :=
  ∃ ρ : 𝔸 → ℕ, CpShR σ P g ρ

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

structure FwdAtW (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y)
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop where
  fixG : ∀ a ∈ G, θ a = a
  names : ∃ s : Finset 𝔸, s ⊆ r.1 ∧ Supports (↑s : Set 𝔸) r.2.1 ∧ Supports (↑s : Set 𝔸) r.2.2 ∧
    ∀ a ∈ s, θ a ∈ l.1
  restOut : r.2.2.1.out = FMap.empty
  gKnown : G ⊆ r.1
  st : l.2.2 = Sum.inl x
  env : x.env = θ • r.2.2.2.2
  round : RoundPool τz (θ • r.2.1) l.2.1
  proph : Proph pre x
  every : ∀ w ∈ x.wait, ∃ u, (w, u) ∈ pre
  preFst : (pre.map Prod.fst).Nodup
  rest : BackPool (bdPerm pre) l.2.1 x (θ • r.2.2.1)
  tbl : BackTbl (bdPerm pre) ∅ l.2.1 x ((θ • r.2.2.1).withTbl (θ • r.2.1).toTbl)
  restTbl : r.2.2.1.toTbl = Tbl.nil
  prodR : BigJoin (r.2.2.1.part ((Env.liberal M sem E F).part r.2.2.2.2)) r.2.2.1.slots r.2.2.2.1
  phase : (r.2.2.1.pool = FMap.empty ∧
      ∃ (g : Part 𝔸 W Fml) (sn : Finset 𝔸), x = LzSt.start S Y g x.env sn ∧
        g = (Env.liberal M sem E F).part x.env ∧
        PreStart M sem E G Rs F l.1 l.2.1 g (LibSt.noFree x.env) sn) ∨
    (r.2.2.1.pool ≠ FMap.empty ∧ r.2.1.out = FMap.empty ∧
      BackInv (Q := E.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
        ((Env.liberal M sem E F).part x.env) (E.part x.env.env))
  libFree : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x.env.pool ∧ Supports (↑s : Set 𝔸) x.env.env ∧
    Disjoint s x.env.free
  tkFree : Disjoint (tkn x.prod) x.env.free
  gFree : Disjoint G x.env.free
  keyFree : Disjoint (l.2.1.pool.dom ∪ l.2.1.out.dom ∪ l.2.1.lk.dom ∪ l.2.1.th.dom ∪
    x.pool.pool.dom ∪ x.pool.out.dom ∪ x.priv) x.env.free
  slotFree : ∀ i ∈ l.2.1.slots, Disjoint (tkn (l.2.1.part (shown x) i)) x.env.free
  privTk : Disjoint (tkn ((Env.liberal M sem E F).part x.env)) x.priv
  freeSeen : x.env.free ⊆ x.seen
  freeWait : Disjoint x.env.free x.wait
  pcFreeL : r.2.2.1.pool ≠ FMap.empty → Disjoint gh.Pc x.env.free
  slotPriv : ∀ i ∈ l.2.1.slots, Disjoint (tkn (l.2.1.part (shown x) i)) x.priv
  privLk : ∀ (n : 𝔸) (φ : Fml) (e : LockE (Part 𝔸 W Fml)), l.2.1.lk.val n = some (φ, e) →
    ∀ r ∈ sem φ, Disjoint (tkn r) x.priv
  privTh : ∀ (n : 𝔸) (φ : Fml) (e : ThrE (Part 𝔸 W Fml)), l.2.1.th.val n = some (φ, e) →
    (∀ r ∈ sem φ, Disjoint (tkn r) x.priv) ∨ (e = .running ∧ n ∉ x.pool.pool.dom)
  cpHeld : ∀ (ℓ : 𝔸) (R : Fml), x.pool.lk.val ℓ = some (R, .held) → ℓ ∉ x.priv →
    ∀ (R' : Fml) (e : LockE (Part 𝔸 W Fml)), l.2.1.lk.val ℓ = some (R', e) → R' = R
  thPriv : x.pool.th.dom ⊆ x.priv
  cpShare : ∃ ρ : 𝔸 → ℕ, CpShR x.pool x.priv ((Env.liberal M sem E F).part x.env) ρ
  loose : ∀ i ∈ l.2.1.slots, ∀ (n : 𝔸) (Q : Fml),
    (l.2.1.part (shown x) i).2.2.2.val n = some ⟨Q⟩ → l.2.1.th.val n = none →
    ∀ p ∈ sem Q, Disjoint (tkn p) x.priv
  knownL : Known (Env.lazyOf M sem E G Rs F) l.1 l.2.1 l.2.2
  knownR : Known (Env.goOn M sem E F d) r.1 r.2.1 r.2.2
  fitL : Fits sem l.2.1 (shown x)
  fitR : Fits sem r.2.1 ((Env.goOn M sem E F d).part r.2.2)

structure FwdAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y)
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop
    extends FwdAtW M sem E own G Rs F τz d θ pre gh x r l where
  dirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free p) →
    ℓ ∉ x.priv → CpReason x.pool.lk x.priv (x.wait ∪ x.env.free) ℓ

instance FwdAt.coeW {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} :
    CoeOut (FwdAt M sem E own G Rs F τz d θ pre gh x r l)
      (FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :=
  ⟨FwdAt.toFwdAtW⟩

def FwdStartOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  ∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml Zr) (σ : Cfg 𝔸 S W Fml Z) (g : Part 𝔸 W Fml)
    (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
    RoundPool τz σr σ → σr.toTbl = σ.toTbl → PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free) →
    Disjoint (tkn g) o.free → Disjoint G o.free →
    Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) o.free →
    (∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) → o.free ⊆ sn →
    Fits sem σ g → g = (Env.liberal M sem E F).part o →
    Known (Env.goOn M sem E F d) D σr
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
    FwdAt M sem E own G Rs F τz d 1 [] ⟨∅⟩ (LzSt.start S Y g o sn)
      (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
      (D, σ, Sum.inl (LzSt.start S Y g o sn))

def FwdStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F τz d θ pre gh x r l →
    (sys M sem (Env.goOn M sem E F d)).step r r' →
    CopyKept θ pre x r.2.1 r'.2.1 → SafeActs M l.2.1 →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    ∃ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
      (l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧ l'.2.2 = l.2.2 ∧
      (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧
      FwdAt M sem E own G Rs F τz d θ' pre gh' x r' l'

def LzStepTo (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (T : Tbl 𝔸 W Fml) (V sn : Finset 𝔸)
    (a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  (∃ lz : MvLbl 𝔸 W Fml Z,
    Move sem a.2.1 ((Env.lazyOf M sem E G Rs F).part a.2.2) lz b.2.1
      ((Env.lazyOf M sem E G Rs F).part b.2.2) ∧ lz.names ⊆ sn ∧ Disjoint lz.names V) ∧
  (∀ m, b.2.1.lk.val m ≠ a.2.1.lk.val m → b.2.1.lk.val m = T.lk.val m) ∧
  ∀ m, b.2.1.th.val m ≠ a.2.1.th.val m → b.2.1.th.val m = T.th.val m

/-- Prediction link and private, thread and ownership facts carried by one matched move. -/
structure MvRec (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y)
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (start : Prop) (D Dl : Finset 𝔸) (q q' : (Env.goOn M sem E F d).Q) (B N : Finset 𝔸)
    (lb : MvLbl 𝔸 W Fml Zr) (acc : Bool) (ek : Prop) : Prop where
  /-- New pairs use real names of the label under the earlier renaming. -/
  link : PreLink θ pre pre' start (D ∩ lb.names) Dl
  priv : x.priv ⊆ x'.priv
  thr : ∀ a ∈ q'.1.pool.dom, a ∈ q.1.pool.dom ∨ θ' a ∈ x'.priv ∨
    ∃ (z : Zr) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont a z p o
  ownLk : ek → ∀ m e, (bdPerm pre' • x'.pool).lk.val m = some e →
    (bdPerm pre • x.pool).lk.val m = some e
  ownTh : ek → ∀ m e, (bdPerm pre' • x'.pool).th.val m = some e →
    (bdPerm pre • x.pool).th.val m = some e

def FwdMoveTo (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (start : Prop) (D : Finset 𝔸) (q : (Env.goOn M sem E F d).Q) (B N : Finset 𝔸)
    (lb : MvLbl 𝔸 W Fml Zr)
    (acc : Bool) (ek : Prop) (r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
    (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
    LzStepTo M sem E G Rs F (θ' • r'.2.1).toTbl x'.env.free x'.seen l s ∧
    Relation.ReflTransGen
      (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
        LzStepTo M sem E G Rs F (θ' • r'.2.1).toTbl x'.env.free x'.seen a b) s l' ∧
    (∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a) ∧
    FwdAt M sem E own G Rs F τz d θ' pre' gh' x' r' l' ∧
    MvRec M sem E F d θ pre x θ' pre' x' start D l.1 q r'.2.2 B N lb acc ek

def FwdMoveToW (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (start : Prop) (D : Finset 𝔸) (q : (Env.goOn M sem E F d).Q) (B N : Finset 𝔸)
    (lb : MvLbl 𝔸 W Fml Zr)
    (acc : Bool) (ek : Prop) (r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
    (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
    LzStepTo M sem E G Rs F (θ' • r'.2.1).toTbl x'.env.free x'.seen l s ∧
    Relation.ReflTransGen
      (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
        LzStepTo M sem E G Rs F (θ' • r'.2.1).toTbl x'.env.free x'.seen a b) s l' ∧
    (∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a) ∧
    FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l' ∧
    MvRec M sem E F d θ pre x θ' pre' x' start D l.1 q r'.2.2 B N lb acc ek

/-- Match eligible right moves under FwdHyp and the stated state and step guards. -/
def FwdMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F d).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
        BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' →
      CopyKept θ pre x σr σr' ∧ Disjoint (θ • lb).given x.env.free) →
    (∀ lz : MvLbl 𝔸 W Fml Z,
        RsThr M sem (Env.liberal M sem E F) d q B N lb q' → TakesOut pre x (θ • lb) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • lb) lz →
      Disjoint lz.given x.env.free) →
    (∀ (a : 𝔸) (p : Part 𝔸 W Fml), RsThr M sem (Env.liberal M sem E F) d q B N lb q' →
      lb = .node (.stop a p) → θ a ∈ x.priv) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ pre x (q.1.pool = FMap.empty) D q B N lb acc
      ((∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
          BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q') ∨
        ∃ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont s z p o)
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

def FwdMoveEnvOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    CopyKept θ pre x σr σr' → Disjoint (θ • lb).given x.env.free →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ pre x (q.1.pool = FMap.empty) D q B N lb acc True
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

def FwdMoveThrOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (l₀ : MvLbl 𝔸 W Fml Y) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → LRel NoRes lb l₀ → BsThr M sem (Env.liberal M sem E F) q B N l₀ q' →
    (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ lz : MvLbl 𝔸 W Fml Z, TakesOut pre x (θ • lb) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • lb) lz →
      Disjoint lz.given x.env.free) →
    (∀ (a : 𝔸) (p : Part 𝔸 W Fml), lb = .node (.stop a p) → θ a ∈ x.priv) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ pre x (q.1.pool = FMap.empty) D q B N lb acc False
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

def FwdMoveContOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FwdHyp M sem E own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (s : 𝔸) (zz : Zr) (rp : Part 𝔸 W Fml) (ot : Option Fml) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z →
    RsThr M sem (Env.liberal M sem E F) d q B N (.cont s zz rp ot) q' →
    (acc = true → F q.2.2.env) →
    Move sem σr q.2.1 (.cont s zz rp ot) σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ lz : MvLbl 𝔸 W Fml Z,
        TakesOut pre x (θ • (.cont s zz rp ot : MvLbl 𝔸 W Fml Zr)) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • (.cont s zz rp ot : MvLbl 𝔸 W Fml Zr)) lz →
      Disjoint lz.given x.env.free) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    FwdMoveTo M sem E own G Rs F τz d θ pre x (q.1.pool = FMap.empty) D q B N
      (.cont s zz rp ot) acc True
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l

end

end SSA.V7f394f5c.SC.Pool
