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

omit [DecidableEq A] [Infinite A] in
theorem publish_eq (ρ y : A) (v : Val A) : publish ρ y v =
    storeThen ρ y (.num 1) (Tree.op (⟨.alloc, (ρ, v)⟩ : (raSig A (Val A)).Act)) := by
  simp only [publish, lower, write, alloc, Tree.mapSig_bind, Tree.mapSig_op, Tree.bind_node, Tree.ret_bind]
  rfl

-- This inversion applies to the prefix with any continuation.
theorem first_step (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y) {c d : Tree (raSig A (Val A)).R X}
    (s : (raW A (Val A)).Step (storeThen ρ y (.num 1) c) (seed τ ρ y) B d w) :
    d = c ∧ ∃ t, 0 < t ∧
      let P := View.zero.set y t
      w.val.val τ = some (.view View.zero) ∧ w.val.val ρ = some (.view P) ∧
      w.val.val y = some (.hist ((Hist.empty.add 0 (.num 0, View.zero)).add t (.num 1, P))) := by
  obtain ⟨_, _, hs, hm, sub, _, _, eq⟩ := (Step.of_sub s).node_inv
  obtain ⟨_, _, _, _, _, _, a, m, ⟨U, H, t, rfl, rfl, lt, _, rfl, rfl⟩, same⟩ :=
    relStep_mem hs hm sub
  simp [seed, start, initial] at a
  simp [seed, start, initial, Heap.single_val, ty.symm, ry.symm] at m
  subst U
  subst H
  refine ⟨eq, t, lt, ?_⟩
  rw [same]
  simp [Store.put_val, tr, ty, ry.symm, seed, start, initial]

theorem second_step {t : ℕ} (pos : 0 < t)
    (a : w.val.val τ = some (.view View.zero)) (b : w.val.val ρ = some (.view (View.zero.set y t)))
    (m : w.val.val y = some (.hist ((Hist.empty.add 0 (.num 0, View.zero)).add t (.num 1, View.zero.set y t))))
    {f : A → Tree (raSig A (Val A)).R X} {d : Tree (raSig A (Val A)).R X}
    (s : (raW A (Val A)).Step (Tree.node (⟨.alloc, (ρ, v)⟩ : (raSig A (Val A)).Act) f) w B d k) :
    ∃ x, d = f x ∧ Published τ y x v k := by
  obtain ⟨_, x, hs, hm, sub, ⟨_, support, dis⟩, dw, eq⟩ := (Step.of_sub s).node_inv
  have da := dis.mono_right (supp_subset (Tree.supports_node_act support))
  obtain ⟨_, _, key, new, _, fresh, _, update⟩ := newStep_mem
    (fun _ _ _ e fix fs => allocF_fix e fix (smul_eq_of_fixes_supp fs)) hs hm sub dw
    (da.mono_right (supp_val_subset_alloc ρ v))
  cases b.symm.trans key
  cases new
  have tx : τ ≠ x := fun e => fresh (e ▸ Store.mem_supp_of_val a)
  have yx : y ≠ x := fun e => fresh (e ▸ Store.mem_supp_of_val m)
  refine ⟨x, eq, yx.symm, t, pos, ?_⟩
  rw [update]
  exact ⟨(Store.put_val_ne _ _ tx).trans a, Store.put_val_self .., (Store.put_val_ne _ _ yx).trans m⟩

theorem publish_shape (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y)
    (e : (raW A (Val A)).Exits (publish ρ y v) (seed τ ρ y) B x w) : Published τ y x v w := by
  rw [publish_eq] at e
  obtain ⟨_, _, _, _, s, more, _⟩ := exits_node e
  obtain ⟨rfl, t, pos, a, b, m⟩ := first_step tr ty ry s
  obtain ⟨_, _, _, _, s', done, _⟩ := exits_node more
  obtain ⟨z, rfl, ready⟩ := second_step pos a b m s'
  obtain ⟨_, rfl, rfl⟩ := (raW A (Val A)).exits_ret_iff.mp done
  exact ready

theorem publish_exists (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y) (v : Val A) :
    ∃ x w, (raW A (Val A)).Exits (publish ρ y v) (seed τ ρ y) {x} x w := by
  let z := seed τ ρ y
  let a : (raSig A (Val A)).Act := ⟨.write, (ρ, y, .num 1)⟩
  let b : (raSig A (Val A)).Act := ⟨.alloc, (ρ, v)⟩
  have key : z.val.val ρ = some (.view View.zero) := by simp [z, seed, start, initial]
  have hist : z.val.val y = some (.hist (Hist.empty.add 0 (.num 0, View.zero))) := by
    simp [z, seed, start, initial, Heap.single_val, ty.symm, ry.symm]
  have someOut : ∃ u l, Out ρ y (writeF y (.num 1)) z.val u l :=
    relStep_ne_none.mp (write_ne_none_iff.mpr ⟨_, _, key, hist⟩)
  obtain ⟨u, l, out⟩ := id someOut
  have st : (raMachine A (Val A)).Step (storeThen ρ y (.num 1) (Tree.op b)) z.val ∅ (Tree.op b) l :=
    Step.node_fin (Tree.finSupp_node_const a ⟨supp b, Tree.supports_op (supp_supports b)⟩)
      (relStep_some someOut) ⟨u, l, out, rfl⟩
  obtain ⟨k, _, s⟩ := st.sub ra_keeps
  obtain ⟨_, t, _, _, view, _⟩ := first_step tr ty ry s
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) k.val ∪ supp b)
  have nw : x ∉ supp k.val := fun e => hx (Finset.mem_union_left _ e)
  have nb : x ∉ supp b := fun e => hx (Finset.mem_union_right _ e)
  let w := k.val.put x (some (.hist (Hist.empty.add 0 (v, View.zero.set y t))))
  have st' : (raMachine A (Val A)).Step (Tree.op b) k.val {x} (Tree.ret x) w := by
    refine step_op_iff.mpr ⟨_, x, newStep_some view rfl,
      ⟨x, nw, fun e => nb (supp_val_subset_alloc ρ v e), rfl⟩, ?_,
      Finset.disjoint_singleton_left.mpr nb, Finset.disjoint_singleton_left.mpr nw, rfl⟩
    change {x} ⊆ supp (𝔸 := A) (x, w)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain ⟨final, _, s'⟩ := st'.sub ra_keeps
  refine ⟨x, final, ?_⟩
  rw [publish_eq]
  simpa [z, b] using Exits.step (M := raW A (Val A)) s (Exits.step s' (.ret ..))

end SSA.SeparationComparison.Reachable.Proofs
