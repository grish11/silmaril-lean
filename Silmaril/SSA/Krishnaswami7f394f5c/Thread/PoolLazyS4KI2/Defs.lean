module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI2
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt RdL S4K)
open _root_.SSA.V79f482db.SC.Pool (StepDark)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable (M sem E own G Rs F Jr J J' sd c c' τ) in
def I2DarkOk : Prop :=
  ∀ (s : 𝔸) (n₀ : ℕ) (t : 𝔸) (ot : Option Fml)
    (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    S4Ctx M sem E own G Rs F Jr J J' sd c c' τ (.thr s n₀) t ot u u' Ls Ls' θ pre gh x r l θ'
      pre' gh' x' r' l' →
    ∀ (h0 : n₀ < Ls.length) (h0' : n₀ < Ls'.length) (n : 𝔸),
      ((∃ (j : ℕ) (hj : j < n₀), ∃ b ∈ (Ls'[j]'(by omega)).2.pre,
          n = (Ls[j]'(by omega)).2.θ⁻¹ b.2) ∨
        (0 < n₀ ∧ ∃ b ∈ pre', n = θ⁻¹ b.2)) →
      StepDark n (Ls[n₀].2.l, Ls[n₀].2.PL, Ls[n₀].2.PT) (Ls'[n₀].2.l, Ls'[n₀].2.PL, Ls'[n₀].2.PT)

variable (M sem E own G Rs F Jr J J' sd c c' τ) in
def I2BeginOk : Prop :=
  ∀ (kd : S4K 𝔸) (t : 𝔸) (ot : Option Fml)
    (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (Ls Ls' : List (RdL M sem E G F c τ Jr))
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
    (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q),
    S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x'
      r' l' →
    ∀ (L₀ : List (RdL M sem E G F c τ Jr)) (p p' pn : RdL M sem E G F c τ Jr),
      Ls = L₀ ++ [p] → Ls' = L₀ ++ [p', pn] → p'.1.1 = p.1.1 → OLCt own t p.2 p'.2 →
      OLStartAt t pn.1.1 pn.2 → OLRd.Fwd own pn.2 →
      ∀ n : 𝔸, ((n ∉ sd ∧ NotGiven M sem G F c c' τ Jr t p.1 p.2 n) ∨
          (∃ b ∈ p'.2.pre, n = p'.2.θ⁻¹ b.2) ∨ (kd = .cont ∧ ∃ b ∈ pre', n = θ'⁻¹ b.2)) →
        NotGiven M sem G F c c' τ Jr t pn.1 pn.2 n

variable (M sem own G c τ) in
def I2AlphaOk : Prop :=
  ∀ (E₀ : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E₀.Q]
    (Rs₀ : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F₀ : E₀.Q → Prop)
    (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q))
    (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
    (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E₀ F₀ (Tree.go c)).Q)
    (l s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A)) (acc : Bool),
    FwdAt M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ pre gh x r l →
    FwdAt M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ' pre' gh' x' r' l' →
    (Env.goOn M sem E₀ F₀ (Tree.go c)).move r.2.2 B N lb acc r'.2.2 →
    Move sem r.2.1 r.2.2.2.1 lb r'.2.1 r'.2.2.2.1 →
    (∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
      BsThr M sem (Env.liberal M sem E₀ F₀) r.2.2 B N l₀ r'.2.2) →
    (sys M sem (Env.lazyOf M sem E₀ G Rs₀ F₀)).move l acc s →
    LzStepTo M sem E₀ G Rs₀ F₀ (θ' • r'.2.1).toTbl x'.env.free x'.seen l s →
    Relation.ReflTransGen (fun a b => (sys M sem (Env.lazyOf M sem E₀ G Rs₀ F₀)).move a false b ∧
      LzStepTo M sem E₀ G Rs₀ F₀ (θ' • r'.2.1).toTbl x'.env.free x'.seen a b) s l' →
    (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) →
    ∀ b ∈ pre', b ∈ pre →
    (∀ (ℓ : 𝔸) (en : Fml × LockE (Part 𝔸 W Fml)), r.2.1.lk.val ℓ = some en →
      r'.2.1.lk.val ℓ ≠ some en → θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ ℓ' ∈ x.pool.lk.dom, (∀ e, x.pool.lk.val ℓ' = some e → e.2.isHeld = false) ∧
        θ⁻¹ (bdPerm pre ℓ') = ℓ) ∧
    ∀ (a : 𝔸) (en : Fml × ThrE (Part 𝔸 W Fml)), r.2.1.th.val a = some en →
      r'.2.1.th.val a ≠ some en → θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
        x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ θ⁻¹ (bdPerm pre a₀) = a

end

end SSA.V7f394f5c.SC.Pool
