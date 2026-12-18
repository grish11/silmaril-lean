module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KGivenR
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv TakeChain sdDark)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn TakesPool)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

def S4GivenReachOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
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
    ∀ p ∈ Ls, ∀ n : 𝔸, NotGiven M sem G F c c' τ Jr t p.1 p.2 n →
    ∀ (D₁ : Finset 𝔸) (σ₁ σ₂ σ₃ : Cfg 𝔸 S W Fml (Y ⊕ A'))
      (q₁ : (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
        (roundF M sem E F)).Q)
      (g₂ g₃ : Part 𝔸 W Fml) (PL₁ PT₁ PL₂ PT₂ : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A')),
      (sdDark M sem
        (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F))
          n).Reach (p.2.l, p.2.PL, p.2.PT) ((D₁, σ₁, q₁), PL₁, PT₁) →
      TakeChain sem σ₁
        ((Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)).part
          q₁) PL₁ PT₁ σ₂ g₂ PL₂ PT₂ →
      Move sem σ₂ g₂ lb σ₃ g₃ → Fits sem σ₃ g₃ → TakesPool PL₂ PT₂ lb → n ∉ lb.given

end

end SSA.V7f394f5c.SC.Pool
