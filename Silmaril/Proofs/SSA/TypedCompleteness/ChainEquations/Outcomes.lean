module

public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Names
public import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Growth
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Outcomes

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.ChainEquations.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Chains (Chain)
open Exchange.Proofs (R X V)

variable {r s : R N Γ A} {γ : (model N).env Γ} {w : Heap N}

private abbrev Ran (r : R N Γ A) (γ : (model N).env Γ) (w : Heap N) (D : Finset N) :=
  ∃ (B : Finset N) (a : (model N).ty A) (q u : Heap N),
    (model N).M.Exits (r.den γ) w B a u ∧ Disjoint B D ∧ Join w q u ∧ Produces r γ a q

-- Choose every binder away from an arbitrary finite set. Ownership of
-- the initial heap is preserved and the rest is exactly the produced heap.
private theorem runs (hc : Chain r) (γ : (model N).env Γ) (w : Heap N) (D : Finset N) : Ran r γ w D := by
  refine induction (F := fun _ t => ∀ γ w, Ran t γ w D) hc ?_ ?_ γ w
  · intro Γ v γ w
    exact ⟨∅, _, emp, w, .ret _ _, Finset.disjoint_empty_left _, join_emp w, .ret _ _⟩
  intro Γ v t _ ih γ w
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp w ∪ supp γ ∪ D)
  simp only [Finset.mem_union, not_or] at hx
  have st := Chains.Proofs.allocStep v t γ w x hx.1.1 hx.1.2
  have hj := Heap.join_single (fun h => hx.1.1 (Heap.dom_subset_supp w h)) ((model N).val v γ)
  obtain ⟨B, a, q, u, he, hd, hq, ha⟩ := ih (γ, x) (w.set x ((model N).val v γ))
  obtain ⟨p, hp, hu⟩ := join_assoc hj hq
  exact ⟨_, a, p, u, .step st he, Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_singleton_left.mpr hx.2, hd⟩, hu, .alloc v hx.1.2 ha hp⟩

-- Cancel the common input only after finding a permutation that
-- fixes that input and the entire environment.
theorem of_out (hr : Chain r) (hs : Chain s) (eq : (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Match r s γ := by
  let D := supp (𝔸 := N) γ ∪ supp w
  obtain ⟨B, a, p, u, he, hd, hj, ha⟩ := runs hr γ w D
  obtain ⟨C, b, q, v, he', hd', hj', hb⟩ := runs hs γ w D
  have h := Existing.Proofs.sound (top_total hr)
  have nf := (h.typ γ w trivial _ _ (join_emp w)).1
  have det := ((h γ).2 .det trivial).1 w trivial _ _ (join_emp w)
  have or' : (model N).M.ExitsTo (r.den γ) w (Res.mk B (a, u)) := ⟨_, _, _, he, rfl⟩
  have os : (model N).M.ExitsTo (s.den γ) w (Res.mk C (b, v)) := ⟨_, _, _, he', rfl⟩
  have same := ((Machine.out_eq_iff.mp eq).2 nf).1
  rcases det.2 with ⟨_, hn⟩ | ⟨_, _, _, hu⟩
  · exact (hn _ or').elim
  obtain ⟨π, e, hf, _⟩ := Res.exists_perm_of_mk_eq
    ((hu _ or').trans (hu _ ((same _).mpr os)).symm) D hd hd'
  have eg : π • γ = γ := smul_eq_of_fixes_supp fun x hx => hf x (Finset.mem_union_left _ hx)
  have ew : π • w = w := smul_eq_of_fixes_supp fun x hx => hf x (Finset.mem_union_right _ hx)
  have ea : π • a = b := congrArg Prod.fst e
  have eu : π • u = v := congrArg Prod.snd e
  have hp := NomSepAlg.join_smul π hj
  rw [ew, eu] at hp
  have hprod := prod_perm π ha
  rw [eg, ea, join_cancel (join_comm hp) (join_comm hj')] at hprod
  exact ⟨b, q, hprod, hb⟩

end SSA.TypedCompleteness.ChainEquations.Proofs
