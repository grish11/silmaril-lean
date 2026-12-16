module

public import Silmaril.SSA.TypedCompleteness.Exchange.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.TypedCompleteness.ChainEquations

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

/-- Record the result and just the heap created by a chain. Each
address is fresh for the parameters and all previously bound names. -/
inductive Produces : {Γ : Ctx sig} → RTm (model N) Γ (.arr A) .reg →
    (model N).env Γ → (model N).ty A → Heap N → Prop
  | ret {Γ : Ctx sig} (v : Tm sig .pure Γ A) (γ : (model N).env Γ) :
      Produces (.app .stoup v) γ ((model N).val v γ) emp
  | alloc {Γ : Ctx sig} (v : Tm sig .pure Γ (.base .val))
      {r : RTm (model N) (.base .loc :: Γ) (.arr A) .reg} {γ : (model N).env Γ}
      {x : N} {a : (model N).ty A} {u w : Heap N} :
      x ∉ supp γ → Produces r (γ, x) a u → Join (Heap.single x ((model N).val v γ)) u w →
      Produces (.op .alloc v r) γ a w

/-- Compare the two programs by *existence* of the same representative.
The actual admitted heap need not be empty or bounded. -/
def Match (r s : RTm (model N) Γ (.arr A) .reg) (γ : (model N).env Γ) : Prop :=
  ∃ a u, Produces r γ a u ∧ Produces s γ a u

end SSA.TypedCompleteness.ChainEquations
