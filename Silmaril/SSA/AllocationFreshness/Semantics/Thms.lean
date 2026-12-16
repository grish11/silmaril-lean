module

public import Silmaril.SSA.AllocationFreshness.Derivability.Thms
import Silmaril.Proofs.SSA.AllocationFreshness.Semantics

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

/-- A witness for every fresh choice, including above an arbitrary frame. -/
theorem direct_exit (γ : (model N).env Γ) (w : Heap N) (x : N)
    (hw : x ∉ supp w) (hg : x ∉ supp γ) :
    (model N).M.Exits ((realize (model N) direct).den γ) w {x} x (w.set x (.num 0)) :=
  Proofs.direct_exit γ w x hw hg

/-- The different real terms have identical computation trees. -/
theorem same_tree (γ : (model N).env Γ) :
    (realize (model N) indirect).den γ = (realize (model N) direct).den γ :=
  Proofs.same_tree γ

/-- Except for domain addresses, only dangling pointers and parameters
can fail a valid post. A uniform bound on dangling pointers suffices. -/
theorem uniform_of_dangling {k : ℕ}
    (h : ∀ γ w, w ∈ P.sat γ → (w.rng \ w.dom).card ≤ k) : EveryFresh P U → Uniform P U :=
  Proofs.uniform_of_dangling h

/-- A sound allocation contract even for unbounded sets of dangling
targets. The semantic typing is total, deterministic and nonblocking. -/
theorem total_of_fresh (hf : EveryFresh P U) :
    ValidReg .tot (.arr _ U .one) (realize (model N) direct) P Fx.detNb :=
  Proofs.total_of_fresh hf

/-- Semantic validity at any exit post checks exactly the fresh addresses.
It includes both safety typings and agreement in every standard frame. -/
theorem valid_iff :
    EqReg (.arr _ U φ) (realize (model N) direct) (realize (model N) indirect) P ↔ EveryFresh P U :=
  Proofs.valid_iff

end SSA.AllocationFreshness
