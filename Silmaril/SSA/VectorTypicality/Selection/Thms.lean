module

public import Silmaril.SSA.VectorTypicality.Defs
import Silmaril.Proofs.SSA.VectorTypicality.Selection

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- A standard environment has ordered data. Two permutations acting
alike on it agree pointwise on its support. -/
theorem names_in_env (π ρ : FinPerm N) (γ : (model N).env Γ)
    (h : π • γ = ρ • γ) : ∀ i ∈ supp γ, π i = ρ i :=
  Proofs.names_in_env π ρ γ h

/-- Choose one orbit of ordered presentations over each orbit of
environments. This preserves existence, without ordering the name type
or assuming that restriction is injective at a fixed vector. -/
theorem select (R : Post N Γ A)
    (hs : ∀ γ ys a u, u ∈ R.sat γ ys a → supp (a, u) ⊆ supp γ ∪ ys.toFinset) :
    ∃ Q : Post N Γ A, Q.Functional ∧ (∀ γ ys a, Q.sat γ ys a ⊆ R.sat γ ys a) ∧
      ∀ γ, (∃ ys a u, u ∈ R.sat γ ys a) → ∃ zs b v, v ∈ Q.sat γ zs b :=
  Proofs.select R hs

end SSA.VectorTypicality
