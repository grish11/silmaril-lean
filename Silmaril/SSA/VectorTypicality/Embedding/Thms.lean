module

public import Silmaril.SSA.VectorTypicality.Rules.Defs
import Silmaril.Proofs.SSA.VectorTypicality.Embedding

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- The extended specification preserves every original derivation,
including effects, total typings and equations at general label types. -/
theorem embed {j : Judg (model N) (effects N)} (h : Der (specs N) (effects N) j) :
    Der (vectorSpecs N) (effects N) j :=
  Proofs.embed h

end SSA.VectorTypicality
