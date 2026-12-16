module

public import Silmaril.SSA.AllocationFreshness.Defs
import Silmaril.Proofs.SSA.AllocationFreshness.Support

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- Every fixed standard data context, including proof-only parameters,
has a uniform finite bound on the number of names in its support. -/
theorem context_bound (Γ : Ctx sig) :
    ∃ k, ∀ γ : (model N).env Γ, (supp (𝔸 := N) γ).card ≤ k :=
  Proofs.context_bound Γ

/-- Conversely one fixed ghost sort can cover any set of at most `k`
names, without requiring an equivariant enumeration. -/
theorem covering_type (k : ℕ) :
    ∃ A : sig.Ty, ∀ D : Finset N, D.card ≤ k → ∃ a : (model N).ty A, D ⊆ supp a :=
  Proofs.covering_type k

end SSA.AllocationFreshness
