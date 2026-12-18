module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Inv.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrRealA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable (M) (sem) in
def MfrCore (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop)
    (e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q) : Prop :=
  ∃ (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (z : Part 𝔸 W Fml) (acc : Bool),
    r'.1 = r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ FitsAt sem r.2.1 r.2.2.2.1 z ∧
    (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).move
      r.2.2 B N lb acc r'.2.2 ∧
    Move sem r.2.1 r.2.2.2.1 lb r'.2.1 r'.2.2.2.1 ∧ Fits sem r'.2.1 r'.2.2.2.1 ∧
    Disjoint B (r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ K r.2.1 r'.2.1 r.2.2 B N lb acc r'.2.2 ∧
    OpaqueRd M sem F c e' r'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A Q : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

def mfrP (L : List (Rd 𝔸 S W Fml Y A Q)) (j : ℕ) : Finset 𝔸 :=
  match L[j]? with
  | some e => e.2.2.1.pool.dom
  | none => ∅

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'} {t : 𝔸} {ot : Option Fml}

variable (M) (sem) in
def MfrThr (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (s : 𝔸)
    (e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  e'.1 = e.1 ∧
  (s ∈ e.2.2.1.pool.dom → ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml),
    FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ Step M sem e.2.2.1 e.2.2.2.2.1 s B N e'.2.2.1 ∧
    Disjoint B (e.2.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ e'.2.1 = e.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧
    e'.2.2.2 = e.2.2.2) ∧
  (s ∉ e.2.2.1.pool.dom → ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml) (l : MvLbl 𝔸 W Fml (Y ⊕ A))
      (l₀ : MvLbl 𝔸 W Fml Y) (σ₂' : Cfg 𝔸 S W Fml Y) (g₁' : Part 𝔸 W Fml),
    FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
    BStep M sem e.2.2.2.1 s B N l₀ σ₂' ∧
    BigJoin (σ₂'.part ((Env.liberal M sem E F).part e.2.2.2.2.2)) σ₂'.slots g₁' ∧
    Move sem e.2.2.1 e.2.2.2.2.1 l e'.2.2.1 g₁' ∧ Disjoint B (e.2.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
    e'.2 = (e.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, e'.2.2.1, (σ₂', g₁', e.2.2.2.2.2)))

variable (M) (sem) in
def MfrEnv (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  e'.1 = e.1 ∧ ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml) (l : MvLbl 𝔸 W Fml (Y ⊕ A))
      (l₀ : MvLbl 𝔸 W Fml Y) (acc : Bool) (x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml ×
        LibSt 𝔸 S W Fml Y E.Q),
    FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
    BsEnv sem (Env.liberal M sem E F) e.2.2.2 B N l₀ acc x' ∧
    Move sem e.2.2.1 e.2.2.2.2.1 l e'.2.2.1 x'.2.1 ∧ Disjoint B (e.2.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
    e'.2 = (e.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, e'.2.2.1, x')

end

end SSA.V7f394f5c.SC.Pool
