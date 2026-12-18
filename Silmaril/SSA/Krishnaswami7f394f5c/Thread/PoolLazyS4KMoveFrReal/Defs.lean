module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrRealA.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrReal
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours Env.liberal LibSt Rd Rounds)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable (M) (sem) in
def MfrAfter (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (t : 𝔸) (ot : Option Fml)
    (rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (L NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))) : Prop :=
  NL.length = L.length ∧
  Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
    (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u' NL ∧
  Colours t u' NL ∧
  (∃ e ∈ NL.head?, ∃ v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q),
    (v = e.2 ∨ (NL.tail = [] ∧ rs.2.1.out ≠ FMap.empty ∧
      (sys M sem (Env.goOn M sem E F (Tree.go c))).step e.2 v)) ∧
    v.1 ⊆ rs.1 ∧ rs.2 = v.2) ∧
  t ∈ u'.2.1.pool.dom ∧ u'.2.1.out = FMap.empty

end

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

def MfrRdThrOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls₁ : List (RdL M sem E G F c τ Jr))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool) (s : 𝔸)
    (l₀ : MvLbl 𝔸 W Fml Y),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q) →
    MFReady M sem E G F c τ Jr t Ls₁ q B N lb →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    LRel NoRes lb l₀ → BStep M sem q.1 s B N l₀ q'.1 → q'.2.2 = q.2.2 →
    ∃ (n : ℕ) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))),
      0 < n ∧ (sys M sem (Env.liberal M sem E F)).step u u' ∧
      MfrAfter sem M E G F J c t ot (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') u'
        (Ls₁.map Prod.fst) NL ∧
      (∃ hn : n < Ls₁.length, s ∈ Ls₁[n].1.2.2.1.pool.dom) ∧
      (∀ j, j ≠ n → mfrP NL j = mfrP (Ls₁.map Prod.fst) j) ∧
      (t ∈ mfrP (Ls₁.map Prod.fst) n ↔ t ∈ mfrP NL n) ∧
      ∀ (i : ℕ) (hi : i < Ls₁.length) (hi' : i < NL.length),
        MfrThr sem M E F s Ls₁[i].1 NL[i]

def MfrRdEnvOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls₁ : List (RdL M sem E G F c τ Jr))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool)
    (l₀ : MvLbl 𝔸 W Fml Y),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q) →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    (∀ (s : 𝔸) (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb ≠ .cont s zz p o) →
    LRel NoRes lb l₀ → BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' →
    ∃ (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))) (acc' : Bool),
      (sys M sem (Env.liberal M sem E F)).move u acc' u' ∧
      MfrAfter sem M E G F J c t ot (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') u'
        (Ls₁.map Prod.fst) NL ∧
      (∀ j, mfrP NL j = mfrP (Ls₁.map Prod.fst) j) ∧
      ∀ (i : ℕ) (hi : i < Ls₁.length) (hi' : i < NL.length),
        MfrEnv sem M E F Ls₁[i].1 NL[i]

def MfrRdEnvLagOk : Prop :=
  S4Hyp M sem E own G Rs F Jr J J' sd c c' τ →
  ∀ (t : 𝔸) (ot : Option Fml) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls₁ : List (RdL M sem E G F c τ Jr))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q q' : (Env.goOn M sem E F (Tree.go c)).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool)
    (l₀ : MvLbl 𝔸 W Fml Y),
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ (D, σr, q) →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 →
    Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    (∀ (s : 𝔸) (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb ≠ .cont s zz p o) →
    LRel NoRes lb l₀ → BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' → σr.out ≠ FMap.empty →
    ∃ (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
      (NL : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))) (acc' : Bool),
      (sys M sem (Env.liberal M sem E F)).move u acc' u' ∧
      MfrAfter sem M E G F J c t ot (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') u'
        (Ls₁.map Prod.fst) NL ∧
      (∀ j, mfrP NL j = mfrP (Ls₁.map Prod.fst) j) ∧
      ∀ (i : ℕ) (hi : i < Ls₁.length) (hi' : i < NL.length),
        MfrEnv sem M E F Ls₁[i].1 NL[i]

end

end SSA.V7f394f5c.SC.Pool
