module

public import Silmaril.SSA.AllocationFreshness.Invariant.Thms
import Silmaril.Proofs.SSA.AllocationFreshness.Derivability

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

/-- Extract the precise exception bound for the direct program. -/
theorem direct_uniform (h : Bounded (.arr _ U φ) (realize (model N) direct) P) :
    Uniform P U :=
  Proofs.direct_uniform h

/-- The bound suffices for an original total, deterministic,
nonblocking typing. The proof names only the exceptions. -/
theorem typed (h : Uniform P U) :
    Der (specs N) (effects N) (.reg .tot (.arr _ U .one)
      (realize (model N) direct) P Fx.detNb) :=
  Proofs.typed h

/-- Exact criterion for the equation between the program and its
routed form, using only the original typing and equation rules. -/
theorem derivable_iff :
    Der (specs N) (effects N) (.eqReg (.arr _ U φ)
      (realize (model N) direct) (realize (model N) indirect) P) ↔ Uniform P U :=
  Proofs.derivable_iff

end SSA.AllocationFreshness
