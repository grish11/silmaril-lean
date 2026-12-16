module

public import Silmaril.SSA.AllocationFreshness.Semantics.Thms
import Silmaril.Proofs.SSA.AllocationFreshness.Contract

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

open HeapTypicality (effects)

variable {P : Assn (model N) Γ} {U : Assn (model N) (.base .loc :: Γ)} {φ : Fx}

/-- The assertion uses only points-to, the pointer constructor,
existential quantification, separating conjunction and complement. -/
theorem unreferenced_iff (γ : (model N).env Γ) (x : N) (w : Heap N) :
    w ∈ (unreferenced (Γ := Γ)).sat (γ, x) ↔ x ∉ w.rng :=
  Proofs.unreferenced_iff γ x w

/-- The standard machine always returns an unreferenced address. -/
theorem unreferenced_valid (P : Assn (model N) Γ) (φ : Fx) :
    EqReg (.arr _ unreferenced φ) (realize (model N) direct) (realize (model N) indirect) P :=
  Proofs.unreferenced_valid P φ

/-- The minimum number of exceptions needed per heap is exactly
the number of distinct dangling targets, counting each once. -/
theorem exceptions_iff (P : Assn (model N) Γ) (k : ℕ) :
    Exceptions (N := N) (Γ := Γ) (l := .arr (.base .loc)) k
      (.arr _ unreferenced .one) P (fun _ => .num 0) (fun _ x => x) ↔
      ∀ γ w, w ∈ P.sat γ → (w.rng \ w.dom).card ≤ k :=
  Proofs.exceptions_iff P k

/-- Sharp characterization for this post in the original calculus. -/
theorem unreferenced_derivable_iff (P : Assn (model N) Γ) (φ : Fx) :
    Der (specs N) (effects N) (.eqReg (.arr _ unreferenced φ)
      (realize (model N) direct) (realize (model N) indirect) P) ↔
      ∃ k, ∀ γ w, w ∈ P.sat γ → (w.rng \ w.dom).card ≤ k :=
  Proofs.unreferenced_derivable_iff P φ

/-- Relative completeness at **every** exit assertion for this pair.
No bound on the heap domain or on internal pointers is needed. -/
theorem all_posts_iff (P : Assn (model N) Γ) (φ : Fx) :
    (∀ U : Assn (model N) (.base .loc :: Γ),
      EqReg (.arr _ U φ) (realize (model N) direct) (realize (model N) indirect) P →
        Der (specs N) (effects N) (.eqReg (.arr _ U φ)
          (realize (model N) direct) (realize (model N) indirect) P)) ↔
      ∃ k, ∀ γ w, w ∈ P.sat γ → (w.rng \ w.dom).card ≤ k :=
  Proofs.all_posts_iff P φ

end SSA.AllocationFreshness
