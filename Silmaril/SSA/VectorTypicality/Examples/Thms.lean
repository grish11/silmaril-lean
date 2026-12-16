module

public import Silmaril.SSA.VectorTypicality.Thms
public import Silmaril.SSA.VectorTypicality.Examples.Defs
public import Silmaril.SSA.HeapTypicality.Examples.Thms
import Silmaril.Proofs.SSA.VectorTypicality.Examples

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
open Silmaril.SSA.AssertionCompleteness HeapTypicality.Examples

/-- Exactly the allocations retained in the heap determine the least
arity, even with no names in the return value. -/
theorem allocations_iff (k b : ℕ) :
    (∃ Q : Post N [] .unit, Q.Functional ∧ Der (vectorSpecs N) (effects N)
      (.eqReg (.arr .unit .top .one) (realize (model N) (allocate k)) (spec b .emp Q) .emp)) ↔
      k ≤ b :=
  Proofs.allocations_iff k b

theorem cells_functional (m n : ℕ) : (cells (N := N) m n).Functional :=
  Proofs.cells_functional m n

/-- Reorder two retained allocations while returning a pointer to
the same logical cell. The two contents need not be equal. -/
theorem swap_allocations (m n : ℕ) (φ : Fx) :
    Der (vectorSpecs N) (effects N) (.eqReg (.arr (.base SBase.loc : sig.Ty) ((cells m n).hidden 2) φ)
      (realize (model N) (two m n false)) (realize (model N) (two n m true)) .emp) :=
  Proofs.swap_allocations m n φ

/-- Two live names can be exchanged inside the same restriction. -/
theorem fixed_vector_not_injective {x y : N} (h : x ≠ y) :
    Res.mk {x, y} (x, y) = Res.mk {x, y} (y, x) ∧ (x, y) ≠ (y, x) :=
  Proofs.fixed_vector_not_injective h

end SSA.VectorTypicality
