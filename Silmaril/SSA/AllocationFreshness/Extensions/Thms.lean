module

public import Silmaril.SSA.AllocationFreshness.Thms
public import Silmaril.SSA.FootprintCompleteness.Dispatch.Thms
public import Silmaril.SSA.HeapTypicality.Thms
import Silmaril.Proofs.SSA.AllocationFreshness.Extensions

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

/-- The right-hand term is exactly the existing real dispatcher
applied to the left-hand block. -/
theorem indirect_route :
    realize (model N) (indirect (Γ := Γ)) =
      FootprintCompleteness.route (.arr (.base .loc)) (realize (model N) direct) :=
  Proofs.indirect_route

omit [Infinite N] in
/-- Each cell contributes at most one pointer target. -/
theorem dangling_le_size (w : Heap N) : (w.rng \ w.dom).card ≤ w.dom.card :=
  Proofs.dangling_le_size w

/-- This same equation has an original derivation at *every* size
bound. The unrestricted judgement has no such derivation. -/
theorem every_size (k : ℕ) :
    Der (specs N) (effects N) (.eqReg (.arr _ (unreferenced (N := N) (Γ := [])) .one)
      (realize (model N) direct) (realize (model N) indirect) (FootprintCompleteness.small k .top)) :=
  Proofs.every_size k

/-- Vector replacement has stoup-let and exhale endpoints even
after an arbitrary substitution. -/
theorem vector_entries : BoundedEntries (VectorTypicality.vectorSpecs N) :=
  Proofs.vector_entries

/-- The additional replacement rule preserves the allocation bound. -/
theorem vector {E : EffAlg (model N)} {j : Judg (model N) E}
    (h : Der (VectorTypicality.vectorSpecs N) E j) : Invariant j :=
  Proofs.vector h

/-- The same sharp derivability test holds for this program pair
in the extended vector calculus. -/
theorem vector_iff :
    Der (VectorTypicality.vectorSpecs N) (effects N) (.eqReg (.arr _ U φ)
      (realize (model N) direct) (realize (model N) indirect) P) ↔ Uniform P U :=
  Proofs.vector_iff

/-- Adding vector replacement does not establish unrestricted C2. -/
theorem not_vector_C2 (E : EffAlg (model N)) : ¬ C2 (VectorTypicality.vectorSpecs N) E :=
  Proofs.not_vector_C2 E

/-- Typicality transfers this equation to every specified implementation
with the fixed data, finite heaps and singleton points-to. -/
theorem class_valid (I : HeapTypicality.Class N) :
    (HeapTypicality.language N).Valid I (LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one)
      direct indirect Assn.top :=
  Proofs.class_valid I

/-- C1 for this particular fixed heap class and its semantic assertion
language also fails. No larger class of models is quantified here. -/
theorem not_fixed_C1 (E : EffAlg (model N)) :
    ¬ (HeapTypicality.language N).C1 (HeapTypicality.distinguished N) (specs N) E :=
  Proofs.not_fixed_C1 E

/-- The unrestricted input has a basis of size zero. The obstruction
to the earlier frame theorem is the lack of upward closure of the post. -/
theorem basis_and_post :
    FootprintCompleteness.Based 0 (.top : Assn (model N) []) ∧
      ¬ FootprintCompleteness.Upward (unreferenced (Γ := []) (N := N)) :=
  Proofs.basis_and_post

end SSA.AllocationFreshness
