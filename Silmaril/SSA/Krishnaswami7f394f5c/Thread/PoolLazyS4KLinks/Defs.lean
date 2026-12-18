module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KLinks
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd)
open _root_.SSA.V79f482db.SC.Pool (CopyKept Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd OpaqueRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable (M) (sem) (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
  (G : Finset 𝔸) (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
  (F : E.Q → Prop) (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
  (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
  (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
  (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A')

def FrLinkMvOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (O : OLRd M sem E G F c τ Jr)
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q q' : (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool)
    (K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop),
    K σr σr' q B N lb acc q' →
    OLOk M sem own G F c τ Jr t e O → e'.1 = e.1 → O.r = (D, σr, q) →
    FitsAt sem σr q.2.1 z →
    (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    OpaqueRd M sem F c e'.2 (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') →
    (∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
        BsEnv sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) q B N l₀ acc q' →
      CopyKept O.θ O.pre O.x σr σr') →
    (∀ (a : 𝔸) (p : Part 𝔸 W Fml),
        RsThr M sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) (Tree.go c)
          q B N lb q' →
      lb = .node (.stop a p) → O.θ a ∈ O.x.priv) →
    (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') ∧
      OLMv own K O O' ∧ OLOk M sem own G F c τ Jr t e' O'

end

end SSA.V7f394f5c.SC.Pool
