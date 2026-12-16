module

public import Silmaril.SSA.LocalDivergence.Orbits.Thms

/-! Nominal outcomes of the active instructions in Neel Krishnaswami's pool. -/

@[expose] public section
namespace SSA.LocalDivergence
universe u
open Nom Pool
variable {A W F V : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A V]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Only the base nodes currently at the roots of live trees are tested,
at the world owned by the individual actor. Outcomes are already quotiented
by renaming of their bound names. -/
def FiniteChoices (M : Machine A S W) (σ : Cfg A S W F V) : Prop :=
  ∀ t k v κ p, σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
    ∀ O, M.step ⟨k, v⟩ p.1 = some O → O.Finite

end SSA.LocalDivergence
