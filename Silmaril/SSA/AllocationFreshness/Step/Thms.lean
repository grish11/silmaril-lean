module

public import Silmaril.SSA.AllocationFreshness.Defs
import Silmaril.Proofs.SSA.AllocationFreshness.Step

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- The top-level allocation exposes one standard machine action. -/
theorem alloc_node (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) (.base .loc :: Γ) l .reg) (γ : (model N).env Γ) :
    (RTm.op SEOp.alloc v r).den γ = Tree.node (R := (model N).sig.R)
      ⟨.inl SEOp.alloc, (model N).val v γ⟩ (fun x => r.den (γ, x)) :=
  Proofs.alloc_node v r γ

/-- Every address fresh for the heap and parameters can actually be
chosen. No determinism or correctness premise on the region is needed. -/
theorem alloc_exit (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) (.base .loc :: Γ) l .reg) (γ : (model N).env Γ) (w : Heap N) (x : N)
    {a : (model N).lab l} (he : r.den (γ, x) = Tree.ret a)
    (hw : x ∉ supp w) (hg : x ∉ supp γ) :
    (model N).M.Exits ((RTm.op SEOp.alloc v r).den γ) w {x} a (w.set x ((model N).val v γ)) :=
  Proofs.alloc_exit v r γ w x he hw hg

/-- The additional cell rules out the read-only effect, even when
the result does not expose its address. -/
theorem alloc_not_ro (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) (.base .loc :: Γ) l .reg) (γ : (model N).env Γ) (w : Heap N)
    (he : ∀ x : N, ∃ a, r.den (γ, x) = Tree.ret a) :
    ¬ (model N).M.RoOut ((RTm.op SEOp.alloc v r).den γ) w :=
  Proofs.alloc_not_ro v r γ w he

end SSA.AllocationFreshness
