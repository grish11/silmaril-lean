module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4Inv.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI6
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

def i6U (T T' : Tbl 𝔸 W Fml) (n : 𝔸) : Prop := T.lk.val n = T'.lk.val n ∧ T.lk.val n ≠ none

def i6Uth (T T' : Tbl 𝔸 W Fml) (a : 𝔸) : Prop := T.th.val a = T'.th.val a ∧ T.th.val a ≠ none

def i6Tr1 (T T' : Tbl 𝔸 W Fml) (O O' : OLRd M sem E G F c τ Jr) : Prop :=
  (∀ n, i6U T T' n → (SSA.V76b54c82.SC.Pool.OLRd.SideLk O) n → (SSA.V76b54c82.SC.Pool.OLRd.SideLk O') n) ∧ ∀ a, i6Uth T T' a → (SSA.V76b54c82.SC.Pool.OLRd.SideTh O) a → (SSA.V76b54c82.SC.Pool.OLRd.SideTh O') a

def i6TrL (T T' : Tbl 𝔸 W Fml) (L L' : List (RdL M sem E G F c τ Jr)) : Prop :=
  (∀ p ∈ L, ∀ n, i6U T T' n → (SSA.V76b54c82.SC.Pool.OLRd.SideLk p.2) n → ∃ p' ∈ L', (SSA.V76b54c82.SC.Pool.OLRd.SideLk p'.2) n) ∧
    ∀ p ∈ L, ∀ a, i6Uth T T' a → (SSA.V76b54c82.SC.Pool.OLRd.SideTh p.2) a → ∃ p' ∈ L', (SSA.V76b54c82.SC.Pool.OLRd.SideTh p'.2) a

def i6Back {Q : Type u} (T T' : Tbl 𝔸 W Fml) (θ θ' : FinPerm 𝔸) (pre pre' : List (𝔸 × 𝔸))
    (x x' : LzSt 𝔸 S W Fml Y Q) (L' : List (RdL M sem E G F c τ Jr)) : Prop :=
  (∀ m v, (bdPerm pre' • x'.pool).lk.val m = some v → v.2.isHeld = false →
    ((bdPerm pre • x.pool).lk.val m = some v ∧ θ'⁻¹ m = θ⁻¹ m ∧ i6U T T' (θ⁻¹ m)) ∨
      ∃ p' ∈ L', (SSA.V76b54c82.SC.Pool.OLRd.SideLk p'.2) (θ'⁻¹ m)) ∧
  ∀ m (Q' : Fml) (p : Part 𝔸 W Fml),
    (bdPerm pre' • x'.pool).th.val m = some (Q', .stopped p) →
    ((bdPerm pre • x.pool).th.val m = some (Q', .stopped p) ∧ θ'⁻¹ m = θ⁻¹ m ∧
      i6Uth T T' (θ⁻¹ m)) ∨ ∃ p' ∈ L', (SSA.V76b54c82.SC.Pool.OLRd.SideTh p'.2) (θ'⁻¹ m)

end

end SSA.V7f394f5c.SC.Pool
