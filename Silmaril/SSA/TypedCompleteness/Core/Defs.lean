module

public import Silmaril.SSA.TypedCompleteness.Direct.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.TypedCompleteness.Core

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}


/-- Remove an arbitrary subheap disjoint from the visited addresses.
The smaller execution is still safe, with the same return, the same
private binders and that subheap removed from the final heap. -/
def Replays (r : RTm (model N) Γ (.arr A) .reg) (γ : (model N).env Γ)
    (w : Heap N) (D B : Finset N) (a : (model N).ty A) (u : Heap N) : Prop :=
  ∀ h g, Join h g w → Disjoint D g.dom →
    ¬ (model N).M.Faults (r.den γ) h ∧ ∃ q, (model N).M.Exits (r.den γ) h B a q ∧ Join q g u

/-- A comparison at the universal postcondition on an exact input.
Semantic safety of just the left side suffices. -/
def ExactC2 (N : Type) [DecidableEq N] [Infinite N] : Prop :=
  ∀ {Γ A d n e m} (P : Assn (model N) Γ) (r s : RTm (model N) Γ (.arr A) .reg),
    Block A d n r → Block A e m s → Exact P →
    (∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults (r.den γ) w ∧
      (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) →
    Der (specs N) (effects N) (.eqReg (.arr A .top .one) r s P)

end SSA.TypedCompleteness.Core
