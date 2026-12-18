module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Defs
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4Inv
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours Env.liberal LibSt Rd Rounds)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start SafeActs bdPerm tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (CopyKept Env.roundEnv GivenChainOk StageOk)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree PEHyp RoundPool sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd OpaqueRd RawChain olStart roundF roundRs slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

structure OLOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸)
    (G : Finset 𝔸) (F : E.Q → Prop) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (t : 𝔸)
    (e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) (O : OLRd M sem E G F c τ Jr) : Prop where
  real : OpaqueRd M sem F c e.2 O.r
  fwd : FwdAt M sem (Env.roundEnv M sem E F) own G (roundRs G c τ Jr) (roundF M sem E F)
    (Sum.map id τ) (Tree.go c) O.θ O.pre O.gh O.x O.r O.l
  run : (sdSys M sem
      (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F))).Reach
    (olStart M sem G F c τ Jr t e.1 O.sn) (O.l, O.PL, O.PT)
  free : O.x.env.free = ∅
  fixD : ∀ a ∈ e.1.D, O.θ a = a
  startD : e.1.D ⊆ O.r.1
  snD : O.sn ⊆ e.1.D
  start : Start (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F))
    e.1.D e.1.T t e.1.p e.1.o (olStart M sem G F c τ Jr t e.1 O.sn).1.2.2
  fit0 : Fits sem (olStart M sem G F c τ Jr t e.1 O.sn).1.2.1
    ((Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)).part
      (olStart M sem G F c τ Jr t e.1 O.sn).1.2.2)
  preKn : PreKn O.θ O.pre O.r.1 O.l.1

def NoExp {X Q : Type u} (sem : Fml → Set (Part 𝔸 W Fml)) (σ : Cfg 𝔸 S W Fml X)
    (gL : Part 𝔸 W Fml) (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y Q) : Prop :=
  ∀ (g₀ g' : Part 𝔸 W Fml) (σ' : Cfg 𝔸 S W Fml X),
    BigJoin (σ.part gL) (σ.slots.filter fun i => slotOwn i) g₀ → RawChain sem σ g₀ σ' g' →
    ∀ ℓ ∈ x.pool.lk.dom \ x.priv, (∀ e, x.pool.lk.val ℓ = some e → e.2.isHeld = false) →
      bdPerm pre ℓ ∉ tkn g'

abbrev RdL (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) : Type u :=
  Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr

structure S4Fr (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') (sd : Finset 𝔸) (t : 𝔸)
    (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q) : Prop where
  sdG : sd ⊆ G
  rounds : Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
    (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u (Ls.map Prod.fst)
  colours : Colours t u (Ls.map Prod.fst)
  head : ∃ p ∈ Ls.head?, ∃ v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q),
    (v = p.1.2 ∨ (Ls.tail = [] ∧ r.2.1.out ≠ FMap.empty ∧
      (sys M sem (Env.goOn M sem E F (Tree.go c))).step p.1.2 v)) ∧
    v.1 ⊆ r.1 ∧ r.2 = v.2
  i1 : ∀ p ∈ Ls, OLOk M sem own G F c τ Jr t p.1 p.2
  later : ∀ (L₁ L₂ : List (RdL M sem E G F c τ Jr)) (p : RdL M sem E G F c τ Jr),
    Ls = L₁ ++ p :: L₂ →
    ∀ s : 𝔸, s ∈ p.2.r.2.2.1.pool.dom ↔ (∃ p' ∈ L₂, s ∈ p'.1.2.2.1.pool.dom) ∨
      (s = t ∧ t ∈ u.2.1.pool.dom ∧ ∀ p' ∈ Ls, t ∉ p'.1.2.2.1.pool.dom)
  tin : t ∈ u.2.1.pool.dom
  startJ : ∀ p ∈ Ls, G ⊆ p.1.1.D ∧
    Supports (↑p.1.1.D : Set 𝔸) (Tree.ret p.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
    (p.1.1.x, p.1.1.p) ∈ J p.1.1.D

def S4I2 (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (t : 𝔸) (Ls : List (RdL M sem E G F c τ Jr)) : Prop :=
  Ls.Pairwise fun pj pi => ∀ b ∈ pj.2.pre,
    NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pj.2.θ⁻¹ b.2)

def S4I2k (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (t : 𝔸) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (Lt : List (RdL M sem E G F c τ Jr)) : Prop :=
  ∀ pi ∈ Lt, ∀ b ∈ pre, NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (θ⁻¹ b.2)

def S4I3 (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (t : 𝔸) (θ : FinPerm 𝔸) (free : Finset 𝔸)
    (Ls : List (RdL M sem E G F c τ Jr)) : Prop :=
  ∀ pi ∈ Ls, ∀ n : 𝔸, θ n ∈ free → NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ n)

def S4I4 (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Ls : List (RdL M sem E G F c τ Jr)) : Prop :=
  ∀ p ∈ Ls, NoExp sem p.2.l.2.1
    ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part p.2.x.env) p.2.pre p.2.x

def OLRd.SideLk {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop} (O : OLRd M sem E G F c τ Jr) (n : 𝔸) : Prop :=
  O.θ n ∈ O.PL ∧ O.l.2.1.lk.val (O.θ n) = (O.θ • O.r.2.1).lk.val (O.θ n)

def OLRd.SideTh {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop} (O : OLRd M sem E G F c τ Jr) (a : 𝔸) : Prop :=
  O.θ a ∈ O.PT ∧ O.l.2.1.th.val (O.θ a) = (O.θ • O.r.2.1).th.val (O.θ a)

def S4I5 {Q : Type u} (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') (θ : FinPerm 𝔸)
    (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y Q) (free : Finset 𝔸)
    (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (Ls : List (RdL M sem E G F c τ Jr)) : Prop :=
  (∀ (ℓ n : 𝔸), ∀ e, σr.lk.val ℓ = some e →
    n ∈ supp (𝔸 := 𝔸) e.2.part → θ n ∈ free →
    (∃ p ∈ Ls.head?, OLRd.SideLk p.2 ℓ) ∨
    ∃ ℓ₀ ∈ x.pool.lk.dom, bdPerm pre ℓ₀ = θ ℓ ∧
      ∀ e₀, x.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false) ∧
  ∀ (a n : 𝔸), ∀ e, σr.th.val a = some e →
    n ∈ supp (𝔸 := 𝔸) e.2.part → θ n ∈ free →
    (∃ p ∈ Ls.head?, OLRd.SideTh p.2 a) ∨
    ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
      x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ bdPerm pre a₀ = θ a

def OwnSided {Q : Type u} (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') (θ : FinPerm 𝔸)
    (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y Q) (L : List (RdL M sem E G F c τ Jr)) : Prop :=
  (∀ ℓ ∈ x.pool.lk.dom, (∀ e, x.pool.lk.val ℓ = some e → e.2.isHeld = false) →
    ∃ p' ∈ L, OLRd.SideLk p'.2 (θ⁻¹ (bdPerm pre ℓ))) ∧
  ∀ (a : 𝔸) (Q' : Fml) (p : Part 𝔸 W Fml), x.pool.th.val a = some (Q', ThrE.stopped p) →
    ∃ p' ∈ L, OLRd.SideTh p'.2 (θ⁻¹ (bdPerm pre a))

def S4I6 (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Ls : List (RdL M sem E G F c τ Jr)) : Prop :=
  ∀ (L₁ L₂ : List (RdL M sem E G F c τ Jr)) (p : RdL M sem E G F c τ Jr),
    Ls = L₁ ++ p :: L₂ → OwnSided M sem E G F Jr c τ p.2.θ p.2.pre p.2.x L₂

structure S4Dk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (t : 𝔸) (Ls : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) : Prop where
  i2 : S4I2 M sem E G F Jr c c' τ t Ls
  i2k : S4I2k M sem E G F Jr c c' τ t θ pre Ls.tail
  i3 : S4I3 M sem E G F Jr c c' τ t θ x.env.free Ls
  i4 : S4I4 M sem E G F Jr c τ Ls
  i4k : NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x
  i5 : S4I5 M sem E G F Jr c τ θ pre x x.env.free r.2.1 Ls
  i6 : S4I6 M sem E G F Jr c τ Ls
  i6k : OwnSided M sem E G F Jr c τ θ pre x Ls.tail
  restPriv : ∀ a ∈ r.2.2.1.pool.dom, a ≠ t → θ a ∈ x.priv
  restPrivR : ∀ p ∈ Ls, ∀ a ∈ p.2.r.2.2.1.pool.dom, a ≠ t → p.2.θ a ∈ p.2.x.priv
  preKn : PreKn θ pre r.1 l.1

/-- Stage invariant combining the frame and the conditions on names and copies. -/
structure S4At (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (sd : Finset 𝔸) (t : 𝔸) (ot : Option Fml)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) : Prop
    extends S4Fr M sem E own G F Jr J c τ sd t ot u Ls r,
      S4Dk M sem E G Rs F Jr c c' τ t Ls θ pre x r l

def S4Inv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (sd : Finset 𝔸) (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) : Prop :=
  ∃ (t : 𝔸) (ot : Option Fml)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr)),
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

/-- Proposed stage entry and preservation. Krishnaswami reports that the
general statement fails for self-referential and cyclic free copies.
See the edition guide for the limits of the conditional results. -/
def S4KeepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  FwdHyp M sem E own G Rs F (Sum.map id τ) (Tree.go c) Jr →
  PEHyp M sem own →
  GivenChainOk (X := Y ⊕ A') M sem (fun _ => ∅) own →
  (∀ (E' : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E'.Q] (G' : Finset 𝔸)
      (Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F' : E'.Q → Prop)
      (Jr' : Y ⊕ A → Part 𝔸 W Fml → Prop),
      FwdStepOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr' ∧
      FwdMoveOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr') →
  UnifHypR M sem J J' sd c c' τ →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  (∀ (D : Finset 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), G ⊆ D →
    (z, p) ∈ sumPost Set.univ (J D) → Jr z p) →
  (∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml (Y ⊕ A'))
      (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
    RoundPool (Sum.map id τ) σr σ → σr.toTbl = σ.toTbl →
    PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free) →
    Disjoint (tkn g) o.free → Disjoint G o.free →
    Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) o.free →
    (∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) → o.free ⊆ sn → Fits sem σ g →
    g = (Env.liberal M sem E F).part o →
    Known (Env.goOn M sem E F (Tree.go c)) D σr
      ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
    StageOk M sem J sd G c c' τ D σr g o →
    S4Inv M sem E own G Rs F Jr J c c' τ sd 1 [] (LzSt.start S Y g o sn)
      (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
      (D, σ, Sum.inl (LzSt.start S Y g o sn))) ∧
  (∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l →
    S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x r l →
    (sys M sem (Env.goOn M sem E F (Tree.go c))).step r r' → SafeActs M l.2.1 →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    CopyKept θ pre x r.2.1 r'.2.1 ∧
    ∀ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
      (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' → l'.2.2 = l.2.2 →
      (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) →
      FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre gh' x r' l' →
      S4Inv M sem E own G Rs F Jr J c c' τ sd θ' pre x r' l') ∧
  (∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
      (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
      (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
      (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l →
    S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    (∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
        BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' →
      CopyKept θ pre x σr σr' ∧ Disjoint (θ • lb).given x.env.free) ∧
    (∀ lz : MvLbl 𝔸 W Fml (Y ⊕ A'),
        RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N lb q' → TakesOut pre x (θ • lb) →
        LRel (fun (z : Y ⊕ A) (z' : Y ⊕ A') => z' = Sum.map id τ z) (θ • lb) lz →
      Disjoint lz.given x.env.free) ∧
    (∀ (a : 𝔸) (p : Part 𝔸 W Fml),
        RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N lb q' →
        lb = .node (.stop a p) → θ a ∈ x.priv) ∧
    ∀ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
      (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s →
      Relation.ReflTransGen
        (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' →
      (∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a) →
      PreLink θ pre pre' (q.1.pool = FMap.empty) D l.1 →
      FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ' pre' gh' x'
        (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l' →
      S4Inv M sem E own G Rs F Jr J c c' τ sd θ' pre' x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l')

end

end SSA.V76b54c82.SC.Pool
