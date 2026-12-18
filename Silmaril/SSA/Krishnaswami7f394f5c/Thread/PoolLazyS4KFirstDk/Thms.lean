module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepB.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KFirstDk

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KFirstDk
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem supports_one_parts {X : Type u} [Nominal 𝔸 X] {sp : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
    (h : Supports (↑sp : Set 𝔸) (Cfg.one T t c p o)) :
    Supports (↑sp : Set 𝔸) c ∧ supp (𝔸 := 𝔸) p ⊆ sp ∧ t ∈ sp ∧ supp (𝔸 := 𝔸) o ⊆ sp ∧
      Supports (↑sp : Set 𝔸) T :=
  proof_supports_one_parts h

theorem s4FirstDkOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4FirstDkOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4FirstDkOk

end

end SSA.V7f394f5c.SC.Pool
