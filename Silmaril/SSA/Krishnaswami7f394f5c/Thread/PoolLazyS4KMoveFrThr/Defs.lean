module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrRealA.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrThr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd RoundAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

def MftR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (t s : 𝔸) (B : Finset 𝔸)
    (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
    (e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env) (fun D => sumPost Set.univ (J D))
    (fun _ => ∅) t e'.1 u' e'.2 ∧
  MfrThr sem M E F s e e' ∧ (s ∉ e.2.2.1.pool.dom → e'.2.2.1.pool = e.2.2.1.pool) ∧
  (s ∈ e.2.2.1.pool.dom → e'.2.2.2 = e.2.2.2) ∧
  (s ∈ e.2.2.1.pool.dom → ∃ (N₁ : Finset 𝔸),
    Step M sem e.2.2.1 e.2.2.2.2.1 s B N₁ e'.2.2.1)

end

end SSA.V7f394f5c.SC.Pool
