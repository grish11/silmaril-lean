module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFut
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.Sys

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Sys

section

variable {St : Type*} {S : Sys St} {FQ BQ P : St → Prop}

/-- Divergence at a reachable marked state, infinitely many marked moves,
or a reachable state that is both marked and bad. -/
def Fut (S : Sys St) (FQ BQ : St → Prop) (u : St) : Prop :=
  (∃ w, S.Reach u w ∧ FQ w ∧ S.Div w) ∨ S.Inf u ∨ ∃ w, S.Reach u w ∧ FQ w ∧ BQ w

end

end SSA.V76b54c82.Sys

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt lzOf)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

def libFQ {X : Type u} (F : E.Q → Prop)
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml Y E.Q) : Prop :=
  F w.2.2.env

def libBQ {X Q : Type u} (w : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml Y Q) : Prop :=
  w.2.2.pool.AtBot

def goFQ {Zr : Type u} (F : E.Q → Prop)
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml Zr ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q) × Bool)) : Prop :=
  F w.2.2.1.2.2.env

def goBQ {Zr Q : Type u}
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml Zr ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y Q) × Bool)) : Prop :=
  w.2.2.1.1.AtBot ∨ w.2.2.1.2.2.pool.AtBot

def lzFQ {Zr : Type u} (F : E.Q → Prop)
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml Zr ×
      ((LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) ⊕
        (LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) × Part 𝔸 W Fml)) × Bool)) : Prop :=
  (∃ x, w.2.2.1 = Sum.inl x) ∧ F (lzOf w.2.2.1).env.env

def lzBQ {Zr Q : Type u}
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml Zr ×
      ((LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q) ⊕
        (LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q) × Part 𝔸 W Fml)) × Bool)) : Prop :=
  (lzOf w.2.2.1).pool.AtBot ∨ (lzOf w.2.2.1).env.pool.AtBot

def lzFQ₀ {Zr : Type u} (F : E.Q → Prop)
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml Zr ×
      (LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) ⊕
        (LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) × Part 𝔸 W Fml))) : Prop :=
  (∃ x, w.2.2 = Sum.inl x) ∧ F (lzOf w.2.2).env.env

def lzBQ₀ {Zr Q : Type u}
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml Zr ×
      (LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q) ⊕
        (LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q) × Part 𝔸 W Fml))) : Prop :=
  (lzOf w.2.2).pool.AtBot ∨ (lzOf w.2.2).env.pool.AtBot

def goFQ₀ {Zr : Type u} (F : E.Q → Prop)
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml Zr ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  F w.2.2.2.2.env

def goBQ₀ {Zr Q : Type u}
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml Zr ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y Q)) : Prop :=
  w.2.2.1.AtBot ∨ w.2.2.2.2.pool.AtBot

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

abbrev lazyGateF (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A') :=
  (Env.lazyOf M sem E G (RsOf G J c τ) F).gate fun q => F (lzOf q).env.env

end

end SSA.V76b54c82.SC.Pool
