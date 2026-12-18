module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwdRun
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

def sfwKeep {St : Type*} (U : Sys St) (ok : St → St → Prop) : Sys St where
  step v v' := U.step v v' ∧ ok v v'
  move v b v' := U.move v b v' ∧ ok v v'
  bot := U.bot

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

def RealTrOk {Zr Q : Type u} (Jr : Zr → Part 𝔸 W Fml → Prop)
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × Q)) : Prop :=
  r'.2.2.1.out = FMap.empty ∧ (r.2.2.1.pool ≠ FMap.empty → r'.2.2.1.pool ≠ FMap.empty) ∧
    (r'.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) ∧
    ∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), r.2.1.out.val s = some (z, p) → Jr z p

def KeepsInr {X : Type u} (σ σ' : Cfg 𝔸 S W Fml (Y ⊕ X)) : Prop :=
  ∀ (s : 𝔸) (x : X) (r : Part 𝔸 W Fml), σ.out.val s = some (Sum.inr x, r) →
    σ'.out.val s = some (Sum.inr x, r)

def FwdContInlOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (τ : A → A')
    (d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y) : Prop :=
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (θ θ' : FinPerm 𝔸) (pre pre' : List (𝔸 × 𝔸)) (gh gh' : BkGh 𝔸)
    (x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F d).Q)
    (l s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F (Sum.map id τ) d θ pre gh x r l →
    FwdAt M sem E own G Rs F (Sum.map id τ) d θ' pre' gh' x' r' l' →
    (sys M sem (Env.goOn M sem E F d)).move r acc r' →
    (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) →
    r'.2.1.out ≠ r.2.1.out → KeepsInr r.2.1 r'.2.1 →
    (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s →
    Relation.ReflTransGen
      (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' →
    KeepsInr l.2.1 s.2.1 ∧
      Relation.ReflTransGen
        (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
          KeepsInr a.2.1 b.2.1) s l'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {G : Finset 𝔸} {F : E.Q → Prop}

def LzInv (F : E.Q → Prop) (G : Finset 𝔸) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  F x.env.env ∧ G ⊆ x.seen ∧ Disjoint G x.wait

end

end SSA.V76b54c82.SC.Pool
