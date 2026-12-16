module

public import Silmaril.SSA.AllocationFreshness.Contract.Thms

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

private theorem difference (w : Heap N) : w.rng \ w.dom = supp (𝔸 := N) w \ w.dom := by
  rw [Heap.supp_eq]
  ext
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- A heap of exactly `k` cells can have `k` distinct dangling targets. -/
theorem Proofs.many_dangling (k : ℕ) :
    ∃ w : Heap N, w.dom.card = k ∧ (w.rng \ w.dom).card = k := by
  induction k with
  | zero =>
    refine ⟨emp, rfl, ?_⟩
    rw [difference, NomSepAlg.supp_emp, Finset.empty_sdiff, Finset.card_empty]
  | succ k ih =>
    obtain ⟨w, hd, hr⟩ := ih
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) w)
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x (supp (𝔸 := N) w))
    have hxd : x ∉ w.dom := fun h => hx (Heap.dom_subset_supp w h)
    have hyd : y ∉ w.dom := fun h => hy (Finset.mem_insert_of_mem (Heap.dom_subset_supp w h))
    refine ⟨w.set x (.name y), by rw [Heap.set_dom, Finset.card_insert_of_notMem hxd, hd], ?_⟩
    rw [difference, Heap.supp_set_fresh hxd, Val.supp_name, Heap.set_dom]
    rw [difference] at hr
    have eq : (supp (𝔸 := N) w ∪ insert x {y}) \ insert x w.dom = insert y (supp w \ w.dom) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hy ⊢
      grind
    rw [eq, Finset.card_insert_of_notMem, hr]
    exact fun h => hy (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp h).1)

/-- No uniform bound for the unreferenced-address post on unrestricted inputs. -/
theorem Proofs.not_uniform (γ : (model N).env Γ) :
    ¬ Uniform (.top : Assn (model N) Γ) unreferenced := by
  rintro ⟨k, hk⟩
  obtain ⟨w, _, hw⟩ := Proofs.many_dangling (N := N) (k + 1)
  have le := (exceptions_iff _ k).mp hk γ w trivial
  omega

/-- In the original calculus the allocation cannot even be typed
at this contract in either mode, for any sequential effect algebra. -/
theorem Proofs.not_typable (γ : (model N).env Γ) {E : EffAlg (model N)} {m : Mode} {ε : E.E Γ} :
    ¬ Der (specs N) E (.reg m (.arr _ unreferenced φ) (realize (model N) direct) .top ε) := by
  exact fun h => Proofs.not_uniform γ (direct_uniform (original h))

/-- No right-hand term works, even with arbitrary labels, loops or
ghost code inside the derivation. This includes the self-equation. -/
theorem Proofs.not_derivable (γ : (model N).env Γ) {E : EffAlg (model N)}
    {u : RTm (model N) Γ (.arr (.base .loc)) .reg} :
    ¬ Der (specs N) E (.eqReg (.arr _ unreferenced φ) (realize (model N) direct) u .top) := by
  exact fun h => Proofs.not_uniform γ (direct_uniform (original h).1)

/-- Distinct, closed, real terms of the four-action loop-free fragment. -/
theorem Proofs.syntax_pair :
    heapStraight (direct (Γ := [])) ∧ heapStraight (indirect (Γ := [])) ∧
      direct (Γ := []) ≠ indirect := by
  have hd : heapStraight (direct (Γ := [])) := ⟨nofun, trivial⟩
  exact ⟨hd, ⟨trivial, hd⟩, nofun⟩

/-- A single equation with valid framed typings and identical outcomes
that has no derivation in the pinned calculus. -/
theorem Proofs.counterexample (E : EffAlg (model N)) :
    let L := LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one
    let r := realize (model N) (direct (Γ := []))
    let s := realize (model N) (indirect (Γ := []))
    EqReg L r s .top ∧ ¬ Der (specs N) E (.eqReg L r s .top) := by
  exact ⟨unreferenced_valid _ _, Proofs.not_derivable (Γ := []) .unit⟩

/-- Negative answer to the public C2 formulation with the original
standard specifications and any sequential effect algebra. -/
theorem Proofs.not_C2 (E : EffAlg (model N)) : ¬ C2 (specs N) E := by
  obtain ⟨hv, hn⟩ := Proofs.counterexample E
  exact fun h => hn (h _ _ _ _ Proofs.syntax_pair.1 Proofs.syntax_pair.2.1 hv)

end SSA.AllocationFreshness
