module

public import Silmaril.SSA.VectorTypicality.Semantics.Thms
import Silmaril.Proofs.SSA.VectorTypicality.Replacement

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- The witness and its heap mention only the parameters of a functional post. -/
theorem support {Q : Post N Γ A} (hq : Q.Functional)
    {γ : (model N).env Γ} {ys : List N} {a : (model N).ty A} {u : Heap N}
    (hu : u ∈ Q.sat γ ys a) : supp (a, u) ⊆ supp γ ∪ ys.toFinset :=
  Proofs.support hq hu

/-- Vector replacement on every framed input, including divergence.
The code need only be total and nonblocking with the hidden post. -/
theorem replace {P : Assn (model N) Γ} {Q : Post N Γ A} {n : ℕ}
    {c : RTm (model N) Γ (.arr A) .reg} {ε : Fx}
    (hp : Exact P) (hq : Q.Functional)
    (hc : ValidReg .tot (.arr A (Q.hidden n) .one) c P ε) (hnb : ε.nb) :
    AgreeReg c (spec n P Q) P :=
  Proofs.replace hp hq hc hnb

/-- Even outside the block fragment, an agreeing code's every exit fits
the arity. Free names and irrelevant binders do not count. -/
theorem necessary {P : Assn (model N) Γ} {Q : Post N Γ A} {k : ℕ}
    {r : RTm (model N) Γ (.arr A) .reg} (hp : Exact P) (hq : Q.Functional)
    (ha : AgreeReg r (spec k P Q) P) {γ : (model N).env Γ} {w : Heap N} (hw : w ∈ P.sat γ)
    {B : Finset N} {a : (model N).ty A} {u : Heap N}
    (hx : (model N).M.Exits (r.den γ) w B a u) : (B ∩ supp (a, u)).card ≤ k :=
  Proofs.necessary hp hq ha hw hx

end SSA.VectorTypicality
