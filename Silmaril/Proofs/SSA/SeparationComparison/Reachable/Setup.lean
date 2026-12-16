module

public import Silmaril.SSA.SeparationComparison.Reachable.Defs

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.2–9.6.
See `NOTICES/KrishnaswamiSSA` for attribution and revision. -/

public section
namespace SSA.SeparationComparison.Reachable.Proofs
open Nom Machine RA SepAlg HeapLaws Silmaril.SSA.RARawTriples

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

open Silmaril.SSA.RAMovingFrame

variable {τ ρ x y : A} {v : Val A} {w k : WStore A (Val A)} {B : Finset A}

abbrev newCell (τ : A) : (raSig A (Val A)).Act := ⟨.alloc, (τ, .num 0)⟩
abbrev newPeer (τ : A) : (raSig A (Val A)).Act := ⟨.fork, τ⟩

variable {f : A → Tree (raSig A (Val A)).R X} {d : Tree (raSig A (Val A)).R X}

omit [Infinite A] in
private theorem withCell (ne : τ ≠ y) :
    (start {τ} (Heap.single y (.num 0))).val =
      (start {τ} Heap.empty).val.put y (some (.hist (Hist.empty.add 0 (.num 0, View.zero)))) := by
  apply Store.ext_val
  funext z
  by_cases e : z = y
  · subst z; simp [start, initial, Heap.single_val, ne.symm]
  simp [start, initial, Heap.single_val, Heap.empty, Store.put_val, e]

omit [Infinite A] in
private theorem withPeer (τ ρ y : A) :
    (seed τ ρ y).val = (start {τ} (Heap.single y (.num 0))).val.put ρ (some (.view View.zero)) := by
  apply Store.ext_val
  funext z
  by_cases e : z = ρ <;> simp [seed, start, initial, Store.put_val, e]

theorem opened (s : (raW A (Val A)).Step (Tree.node (newCell τ) f) (start {τ} Heap.empty) B d w) :
    ∃ y, τ ≠ y ∧ d = f y ∧ w = start {τ} (Heap.single y (.num 0)) := by
  obtain ⟨_, y, hs, hm, sub, ⟨_, support, dis⟩, dw, eq⟩ := (Step.of_sub s).node_inv
  have da := dis.mono_right (supp_subset (Tree.supports_node_act support))
  obtain ⟨_, _, key, new, _, fresh, _, update⟩ := newStep_mem
    (fun _ _ _ e fix fs => allocF_fix e fix (smul_eq_of_fixes_supp fs)) hs hm sub dw
    (da.mono_right (supp_val_subset_alloc τ (.num 0 : Val A)))
  have ty : τ ≠ y := fun e => fresh (e ▸ Store.mem_supp_of_val key)
  simp [start, initial] at key
  cases key
  cases new
  exact ⟨y, ty, eq, Subtype.ext (update.trans (withCell ty).symm)⟩

theorem copied (ty : τ ≠ y)
    (s : (raW A (Val A)).Step (Tree.node (newPeer τ) f) (start {τ} (Heap.single y (.num 0))) B d w) :
    ∃ ρ, τ ≠ ρ ∧ ρ ≠ y ∧ d = f ρ ∧ w = seed τ ρ y := by
  obtain ⟨_, ρ, hs, hm, sub, _, dw, eq⟩ := (Step.of_sub s).node_inv
  obtain ⟨_, _, key, new, _, fresh, _, update⟩ := newStep_mem
    (fun _ _ _ e fix _ => forkF_fix e fix) hs hm sub dw (Finset.disjoint_empty_right _)
  have tr : τ ≠ ρ := fun e => fresh (e ▸ Store.mem_supp_of_val key)
  have ry : ρ ≠ y := by
    intro same
    have missing := Store.val_eq_none fresh
    rw [same, withCell ty, Store.put_val_self] at missing
    cases missing
  simp [start, initial] at key
  cases key
  cases new
  exact ⟨ρ, tr, ry, eq, Subtype.ext (update.trans (withPeer τ ρ y).symm)⟩

-- Choose representatives avoiding any prescribed finite set. This also lets
-- clients compose the setup with a continuation mentioning other free names.
theorem setup_exists (τ : A) (D : Finset A) :
    ∃ y ρ, τ ≠ ρ ∧ τ ≠ y ∧ ρ ≠ y ∧ Disjoint ({y, ρ} : Finset A) D ∧
      (raW A (Val A)).Exits (setup τ) (start {τ} Heap.empty) {y, ρ} (y, ρ) (seed τ ρ y) := by
  let z := start {τ} Heap.empty
  let a := newCell τ
  let b := newPeer τ
  have key : z.val.val τ = some (.view View.zero) := by simp [z, start, initial]
  obtain ⟨y, ny⟩ := Infinite.exists_notMem_finset (D ∪ supp z.val ∪ supp a ∪ supp b)
  simp only [Finset.mem_union, not_or] at ny
  obtain ⟨⟨⟨yd, yz⟩, ya⟩, yb⟩ := ny
  have ty : τ ≠ y := fun e => yz (e ▸ Store.mem_supp_of_val key)
  let m := start {τ} (Heap.single y (.num 0))
  have first : (raMachine A (Val A)).Step (Tree.op a) z.val {y} (Tree.ret y) m.val := by
    refine step_op_iff.mpr ⟨_, y, newStep_some key rfl, ⟨y, yz,
      fun e => ya (supp_val_subset_alloc τ (.num 0 : Val A) e), by rw [show m.val = _ from withCell ty]⟩, ?_,
      Finset.disjoint_singleton_left.mpr ya, Finset.disjoint_singleton_left.mpr yz, rfl⟩
    change {y} ⊆ supp (𝔸 := A) (y, m.val)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain ⟨_, eq, s⟩ := first.sub ra_keeps
  rw [Subtype.ext eq] at s
  have key' : m.val.val τ = some (.view View.zero) := by simp [m, start, initial]
  obtain ⟨ρ, nr⟩ := Infinite.exists_notMem_finset (insert y (D ∪ supp m.val ∪ supp b))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at nr
  obtain ⟨ry, ⟨rd, rm⟩, rb⟩ := nr
  have tr : τ ≠ ρ := fun e => rm (e ▸ Store.mem_supp_of_val key')
  have second : (raMachine A (Val A)).Step (Tree.op b) m.val {ρ} (Tree.ret ρ) (seed τ ρ y).val := by
    refine step_op_iff.mpr ⟨_, ρ, newStep_some key' rfl,
      ⟨ρ, rm, by simp, by rw [withPeer]⟩, ?_,
      Finset.disjoint_singleton_left.mpr rb, Finset.disjoint_singleton_left.mpr rm, rfl⟩
    change {ρ} ⊆ supp (𝔸 := A) (ρ, (seed τ ρ y).val)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain ⟨_, eq', r⟩ := second.sub ra_keeps
  rw [Subtype.ext eq'] at r
  have run₁ : (raW A (Val A)).Exits (Tree.op a) z {y} y m := by
    simpa using Exits.step (M := raW A (Val A)) s (.ret ..)
  have run₂ : (raW A (Val A)).Exits (Tree.op b) m {ρ} ρ (seed τ ρ y) := by
    simpa using Exits.step (M := raW A (Val A)) r (.ret ..)
  have tail : FunSupports (↑({y} : Finset A) : Set A)
      (fun i : A => (Tree.ret (y, i) : Tree (raSig A (Val A)).R (A × A))) := by
    intro π fix i
    rw [Tree.smul_ret]
    change Tree.ret (π y, π i) = _
    rw [fix _ (by simp)]
    rfl
  refine ⟨y, ρ, tr, ty, ry, by simp [yd, rd], ?_⟩
  have endRun := run₂.bind tail (by simp [ry]) (.ret (y, ρ) _)
  have run := run₁.bind (funSupports_two_inner (a := a) (b := b) (f := Prod.mk) (fun _ _ _ => rfl))
    (Finset.disjoint_singleton_left.mpr yb) endRun
  simpa [setup, two, a, b, z] using run

end SSA.SeparationComparison.Reachable.Proofs
