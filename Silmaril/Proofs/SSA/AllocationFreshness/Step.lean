module

public import Silmaril.SSA.AllocationFreshness.Defs

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- The top-level allocation exposes one standard machine action. -/
theorem Proofs.alloc_node (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) (.base .loc :: Γ) l .reg) (γ : (model N).env Γ) :
    (RTm.op SEOp.alloc v r).den γ = Tree.node (R := (model N).sig.R)
      ⟨.inl SEOp.alloc, (model N).val v γ⟩ (fun x => r.den (γ, x)) := by
  refine (Tree.bind_node _ _ _).trans (congrArg (Tree.node _) ?_)
  funext x
  exact Tree.ret_bind _ _

/-- Every address fresh for the heap and parameters can actually be
chosen. No determinism or correctness premise on the region is needed. -/
theorem Proofs.alloc_exit (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) (.base .loc :: Γ) l .reg) (γ : (model N).env Γ) (w : Heap N) (x : N)
    {a : (model N).lab l} (he : r.den (γ, x) = Tree.ret a)
    (hw : x ∉ supp w) (hg : x ∉ supp γ) :
    (model N).M.Exits ((RTm.op SEOp.alloc v r).den γ) w {x} a (w.set x ((model N).val v γ)) := by
  let u := w.set x ((model N).val v γ)
  have sub : {x} ⊆ supp (𝔸 := N) (x, u) := by rw [supp_prod, supp_name]; exact Finset.subset_union_left
  have st : (model N).M.Step ((RTm.op SEOp.alloc v r).den γ) w {x} (Tree.ret a) u :=
    ⟨⟨.inl SEOp.alloc, (model N).val v γ⟩, _, _, x, Proofs.alloc_node v r γ, step_alloc _ _,
      ⟨x, hw, fun h => hg (supp_val v γ h), rfl⟩, sub,
      ⟨_, (RTm.op SEOp.alloc v r).supports_den γ, Finset.disjoint_singleton_left.mpr hg⟩,
      Finset.disjoint_singleton_left.mpr hw, he.symm⟩
  simpa only [Finset.union_empty] using Machine.Exits.step st (.ret _ _)

/-- The additional cell rules out the read-only effect, even when
the result does not expose its address. -/
theorem Proofs.alloc_not_ro (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) (.base .loc :: Γ) l .reg) (γ : (model N).env Γ) (w : Heap N)
    (he : ∀ x : N, ∃ a, r.den (γ, x) = Tree.ret a) :
    ¬ (model N).M.RoOut ((RTm.op SEOp.alloc v r).den γ) w := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp w ∪ supp γ : Finset N)
  have hw : x ∉ supp w := fun h => hx (Finset.mem_union_left _ h)
  obtain ⟨a, ha⟩ := he x
  have run := Proofs.alloc_exit v r γ w x ha hw (fun h => hx (Finset.mem_union_right _ h))
  have ho : (model N).M.ExitsTo ((RTm.op SEOp.alloc v r).den γ) w
      (Res.mk {x} (a, w.set x ((model N).val v γ))) := ⟨_, _, _, run, rfl⟩
  rintro ⟨_, ⟨_, hn⟩ | ⟨_, _, _, hh⟩⟩
  · exact hn _ ho
  obtain ⟨π, e, _⟩ := Res.mk_eq_mk.mp (hh _ ho)
  have eg : π • w.set x ((model N).val v γ) = w := congrArg Prod.snd e
  have hd := congrArg (fun u : Heap N => u.dom.card) eg
  rw [Heap.smul_dom, Finset.card_map, Heap.set_dom,
    Finset.card_insert_of_notMem (fun h => hw (Heap.dom_subset_supp w h))] at hd
  omega

end SSA.AllocationFreshness
