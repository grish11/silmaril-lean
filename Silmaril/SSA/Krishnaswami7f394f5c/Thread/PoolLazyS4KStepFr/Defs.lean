module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KStepFr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours Env.liberal LibSt Rd Rounds)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable (M) (sem)

def SFEarly (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (s : 𝔸)
    (e e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml) (σ₂' : Cfg 𝔸 S W Fml Y) (g₁' : Part 𝔸 W Fml)
    (l : MvLbl 𝔸 W Fml (Y ⊕ A)) (l₀ : MvLbl 𝔸 W Fml Y) (σ' : Cfg 𝔸 S W Fml (Y ⊕ A)),
    e' = (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', (σ₂', g₁', e.2.2.2.2)) ∧
    FitsAt sem e.2.1 e.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
    BStep M sem e.2.2.1 s B N l₀ σ₂' ∧
    BigJoin (σ₂'.part ((Env.liberal M sem E F).part e.2.2.2.2)) σ₂'.slots g₁' ∧
    Move sem e.2.1 e.2.2.2.1 l σ' g₁' ∧ Fits sem σ' g₁' ∧
    Disjoint B (e.1 ∪ supp (𝔸 := 𝔸) z.1)

def SFOpqEarlyOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) : Prop :=
  NomSepAlg.W1 𝔸 W →
  ∀ (s : 𝔸) (e e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q),
    OpaqueRd M sem F c e r → SFEarly sem M E F s e e' → s ∉ r.2.2.1.pool.dom →
    BigJoin (e.2.2.1.part ((Env.liberal M sem E F).part e.2.2.2.2)) e.2.2.1.slots e.2.2.2.1 →
    Disjoint e.2.2.1.pool.dom e.2.2.1.out.dom → e.2.2.2.1.2.2.2.dom ⊆ e.1 →
    ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml) (lb : MvLbl 𝔸 W Fml (Y ⊕ A))
      (σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
      (q' : (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q),
      FitsAt sem r.2.1 r.2.2.2.1 z ∧
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).move r.2.2 B N lb
        false q' ∧
      Move sem r.2.1 r.2.2.2.1 lb σr' q'.2.1 ∧ Fits sem σr' q'.2.1 ∧
      Disjoint B (r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
      (∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
        BsEnv sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) r.2.2 B N l₀
          false q') ∧
      q'.1 = r.2.2.1 ∧
      OpaqueRd M sem F c e' (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')

def SFRealOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (F : E.Q → Prop) (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (p₀ : RdL M sem E G F c τ Jr) (Lt : List (RdL M sem E G F c τ Jr)) (θ : FinPerm 𝔸)
    (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l →
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u (p₀ :: Lt) θ pre x r l →
    (sys M sem (Env.goOn M sem E F (Tree.go c))).step r r' →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    (Lt = [] ∧ r'.2.1.out ≠ FMap.empty ∧
      ∃ v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q),
        (sys M sem (Env.goOn M sem E F (Tree.go c))).step p₀.1.2 v ∧ v.1 ⊆ r'.1 ∧ r'.2 = v.2) ∨
    ∃ (s : 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (e₀' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
      (Lt' : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))),
      (sys M sem (Env.liberal M sem E F)).step u u' ∧
      Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
        (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u' (e₀' :: Lt') ∧
      Colours t u' (e₀' :: Lt') ∧ t ∈ u'.2.1.pool.dom ∧
      (∃ v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q),
        (v = e₀'.2 ∨ (Lt' = [] ∧ r'.2.1.out ≠ FMap.empty ∧
          (sys M sem (Env.goOn M sem E F (Tree.go c))).step e₀'.2 v)) ∧
        v.1 ⊆ r'.1 ∧ r'.2 = v.2) ∧
      ((t ∈ u'.2.1.pool.dom ∧ ∀ e ∈ e₀' :: Lt', t ∉ e.2.2.1.pool.dom) ↔
        (t ∈ u.2.1.pool.dom ∧ ∀ p ∈ p₀ :: Lt, t ∉ p.1.2.2.1.pool.dom)) ∧
      e₀'.1 = p₀.1.1 ∧ s ∈ p₀.1.2.2.1.pool.dom ∧
      (∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml),
        FitsAt sem p₀.1.2.2.1 p₀.1.2.2.2.2.1 z ∧
        Step M sem p₀.1.2.2.1 p₀.1.2.2.2.2.1 s B N e₀'.2.2.1 ∧
        Disjoint B (p₀.1.2.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
        e₀'.2.1 = p₀.1.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ e₀'.2.2.2 = p₀.1.2.2.2) ∧
      List.Forall₂ (fun (p : RdL M sem E G F c τ Jr)
          (e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) =>
        e'.1 = p.1.1 ∧ e'.2.2.1.pool = p.1.2.2.1.pool ∧ SFEarly sem M E F s p.1.2 e'.2) Lt Lt'

end

end SSA.V7f394f5c.SC.Pool
