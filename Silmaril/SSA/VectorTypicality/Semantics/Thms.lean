module

public import Silmaril.SSA.VectorTypicality.Defs
import Silmaril.Proofs.SSA.VectorTypicality.Semantics

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- The nominal exits may be computed at *any* vector fresh for
the environment and frame. The set can be empty. -/
theorem generate_out {Q : Post N Γ A} (hq : Q.Functional)
    {γ : (model N).env Γ} {g : Heap N} {n : ℕ} {ys : List N}
    (hy : Fresh n ys (supp γ ∪ supp g)) :
    (model N).M.OutIs ((generate n Q).den γ) g (Q.outcomes γ ys g) :=
  Proofs.generate_out hq hy

theorem determinate {P : Assn (model N) Γ} (hp : Exact P) (γ : (model N).env Γ) :
    (P.wk (A := .unit)).fam γ |>.Determinate :=
  Proofs.determinate hp γ

/-- Exhale removes exactly the owned part, before generating names.
No extra freshness relative to the consumed heap is required. -/
theorem spec_out {P : Assn (model N) Γ} {Q : Post N Γ A} (hp : Exact P)
    (hq : Q.Functional) {γ : (model N).env Γ} {p g w : Heap N} (hh : p ∈ P.sat γ)
    (j : Join p g w) {n : ℕ} {ys : List N} (hy : Fresh n ys (supp γ ∪ supp g)) :
    (model N).M.OutIs ((spec n P Q).den γ) w (Q.outcomes γ ys g) :=
  Proofs.spec_out hp hq hh j hy

end SSA.VectorTypicality
