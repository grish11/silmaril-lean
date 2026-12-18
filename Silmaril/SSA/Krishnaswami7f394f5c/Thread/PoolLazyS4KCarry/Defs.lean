module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI4.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarry
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv TakeChain)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain roundF slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzSt.shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]

def S4OwnBackOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸) :
    Prop :=
  ∀ {Z Zr : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {E₀ : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E₀.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q},
    FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l →
    ∀ g₀ : Part 𝔸 W Fml,
    BigJoin (l.2.1.part ((Env.liberal M sem E₀ F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) g₀ →
    BigJoin (r.2.1.part ((Env.liberal M sem E₀ F).part r.2.2.2.2))
      (r.2.1.slots.filter fun i => slotOwn i) (θ⁻¹ • g₀)

def S4LibShownOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸) :
    Prop :=
  ∀ {Z Zr : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {E₀ : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E₀.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q},
    FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l →
    NoExp sem l.2.1 ((Env.liberal M sem E₀ F).part x.env) pre x →
    Sub ((Env.liberal M sem E₀ F).part x.env) (SSA.Ve2a996fe.SC.Pool.LzSt.shown x)

def S4NoExpSubOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸) :
    Prop :=
  ∀ {Z Zr : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {E₀ : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E₀.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q},
    FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l →
    NoExp sem l.2.1 ((Env.liberal M sem E₀ F).part x.env) pre x →
    ∀ (g g' : Part 𝔸 W Fml) (σ' : Cfg 𝔸 S W Fml Z),
    Sub g ((Env.liberal M sem E₀ F).part x.env) → RawChain sem l.2.1 g σ' g' →
    ∀ ℓ ∈ x.pool.lk.dom \ x.priv, (∀ e, x.pool.lk.val ℓ = some e → e.2.isHeld = false) →
      bdPerm pre ℓ ∉ g'.2.2.1.dom

def S4CarryChainOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸) :
    Prop :=
  ∀ {Z Zr X' : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 X'] {E₀ : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E₀.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q},
    FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l →
    NoExp sem l.2.1 ((Env.liberal M sem E₀ F).part x.env) pre x →
    ∀ (σ σ' : Cfg 𝔸 S W Fml X') (g g' : Part 𝔸 W Fml),
    σ.toTbl = r.2.1.toTbl → Sub g ((Env.liberal M sem E₀ F).part r.2.2.2.2) →
    RawChain sem σ g σ' g' →
    ∃ σl' : Cfg 𝔸 S W Fml Z, RawChain sem l.2.1 (θ • g) σl' (θ • g') ∧
      ∀ (m : 𝔸) (R : Fml) (q : Part 𝔸 W Fml), σ'.lk.val m = some (R, .free q) →
        σ.lk.val m = some (R, .free q) ∧ σl'.lk.val (θ m) = l.2.1.lk.val (θ m)

def S4TakeSideOk (S : ActSig.{u}) (sem : Fml → Set (Part 𝔸 W Fml)) : Prop :=
  ∀ {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {PL PT PL' PT' : Finset 𝔸}, TakeChain sem σ g PL PT σ' g' PL' PT' →
    ∀ (ℓ : 𝔸) (R : Fml) (q : Part 𝔸 W Fml), ℓ ∈ PL → σ'.lk.val ℓ = some (R, .free q) → ℓ ∈ PL'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

def S4EnvLaterOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    S4TokIn u.2.1 → S4RestCut M sem E G F Jr c τ Ls →
    ∀ (L₁ L₂ : List (RdL M sem E G F c τ Jr)) (pj : RdL M sem E G F c τ Jr),
    Ls = L₁ ++ pj :: L₂ → ∀ pi ∈ L₂, ∀ g : Part 𝔸 W Fml,
    BigJoin (pj.2.r.2.1.part
        ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pj.2.r.2.2.2.2))
      (pj.2.r.2.1.slots.filter fun i => slotOwn i) g →
    Sub g ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pi.2.r.2.2.2.2)

def S4EnvStageOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    S4TokIn u.2.1 → S4RestCut M sem E G F Jr c τ Ls →
    ∀ pi ∈ Ls.tail, ∀ g : Part 𝔸 W Fml,
    BigJoin (r.2.1.part ((Env.liberal M sem E F).part r.2.2.2.2))
      (r.2.1.slots.filter fun i => slotOwn i) g →
    Sub g ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pi.2.r.2.2.2.2)

def S4CarryCoreOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls : List (RdL M sem E G F c τ Jr))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    ∀ pi ∈ Ls,
    NoExp sem pi.2.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pi.2.x.env)
      pi.2.pre pi.2.x →
    ∀ (σ : Cfg 𝔸 S W Fml (Y ⊕ A)) (g : Part 𝔸 W Fml), σ.toTbl = pi.2.r.2.1.toTbl →
    Sub g ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pi.2.r.2.2.2.2) →
    ∀ (m : 𝔸) (q : Part 𝔸 W Fml), RGet sem σ g m q → (SSA.V76b54c82.SC.Pool.OLRd.SideLk pi.2) m →
    ∀ k ∈ supp (𝔸 := 𝔸) q, NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pi.2.θ k) → False

end

end SSA.V7f394f5c.SC.Pool
