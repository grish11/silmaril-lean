module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI3
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt RdL)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv StepDark)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

def I3StDarkOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) : Prop :=
  ∀ (t s : 𝔸) (e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) (O O' : OLRd M sem E G F c τ Jr),
    OLSt own s O O' → OLOk M sem own G F c τ Jr t e O → ∀ m : 𝔸,
    (∀ (ℓ : 𝔸) (en : Fml × LockE (Part 𝔸 W Fml)), O.r.2.1.lk.val ℓ = some en →
      O'.r.2.1.lk.val ℓ ≠ some en → O.θ⁻¹ m ∈ supp (𝔸 := 𝔸) en.2.part → (SSA.V76b54c82.SC.Pool.OLRd.SideLk O) ℓ) →
    (∀ (a : 𝔸) (en : Fml × ThrE (Part 𝔸 W Fml)), O.r.2.1.th.val a = some en →
      O'.r.2.1.th.val a ≠ some en → O.θ⁻¹ m ∈ supp (𝔸 := 𝔸) en.2.part → (SSA.V76b54c82.SC.Pool.OLRd.SideTh O) a) →
    StepDark m (O.l, O.PL, O.PT) (O'.l, O'.PL, O'.PT)

def I3MvSideOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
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
    ∀ p ∈ Ls, ∀ (K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop)
      (O' : OLRd M sem E G F c τ Jr), OLMv own K p.2 O' →
    ∀ k : 𝔸, NotGiven M sem G F c c' τ Jr t p.1 p.2 (p.2.θ k) →
    (∀ (ℓ : 𝔸) (en : Fml × LockE (Part 𝔸 W Fml)), p.2.r.2.1.lk.val ℓ = some en →
      O'.r.2.1.lk.val ℓ ≠ some en → k ∈ supp (𝔸 := 𝔸) en.2.part → ¬ (SSA.V76b54c82.SC.Pool.OLRd.SideLk p.2) ℓ) ∧
    ∀ (a : 𝔸) (en : Fml × ThrE (Part 𝔸 W Fml)), p.2.r.2.1.th.val a = some en →
      O'.r.2.1.th.val a ≠ some en → k ∈ supp (𝔸 := 𝔸) en.2.part → ¬ (SSA.V76b54c82.SC.Pool.OLRd.SideTh p.2) a

def I3BeginOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (L₀ : List (RdL M sem E G F c τ Jr)) (p p' pn : RdL M sem E G F c τ Jr),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls r →
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls' r' →
    Ls = L₀ ++ [p] → Ls' = L₀ ++ [p', pn] → p'.1.1 = p.1.1 → OLCt own t p.2 p'.2 →
    OLStartAt t pn.1.1 pn.2 → OLRd.Fwd own pn.2 →
    ∀ (x' : A) (rp : Part 𝔸 W Fml),
    p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), rp) →
    pn.1.1.x = x' → pn.1.1.p = rp → pn.1.1.D = u.1 →
    (pn.1.1.o = p.1.1.o ∨ pn.1.1.o = p.1.2.2.1.tok.val t) →
    ∀ n : 𝔸, n ∉ sd →
    NotGiven M sem G F c c' τ Jr t p.1 p.2 n → NotGiven M sem G F c c' τ Jr t pn.1 pn.2 n

end

end SSA.V7f394f5c.SC.Pool
