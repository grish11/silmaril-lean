module

public import Silmaril.SSA.SeparationComparison.Reachable.Defs
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Load
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Publish

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.2–9.6.
See `NOTICES/KrishnaswamiSSA` for attribution and revision. -/

public section
namespace SSA.SeparationComparison.Reachable.Proofs
open Nom Machine RA SepAlg HeapLaws Silmaril.SSA.RARawTriples

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

open Silmaril.SSA.RAMovingFrame

variable {τ ρ x y : A} {v : Val A} {w k : WStore A (Val A)} {B : Finset A}

theorem six_reachable (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y)
    (e : (raW A (Val A)).Exits (publish ρ y v) (seed τ ρ y) B x w) :
    let M := raW A (Val A)
    ¬ Current w.val τ ∧ ∃ h g, Join h g w ∧ SC h.val τ (Heap.single x v).val ∧
      ∀ z : WStore A (Val A), z = h ∨ z = w →
        M.out (lower τ (read x)) z ≠ M.out (Tree.ret v) z ∧
        M.out (lower τ (write x v)) z ≠ M.out (Tree.ret Tick.tick) z ∧
        ∀ b c : Val A,
          M.out (lower τ ((write x b).bind fun _ => write x c)) z ≠ M.out (lower τ (write x c)) z ∧
          M.out (lower τ ((write x b).bind fun _ => free x)) z ≠ M.out (lower τ (free x)) z ∧
          M.out (lower τ (allocWrite b c)) z ≠ M.out (lower τ (alloc c)) z ∧
          M.out (lower τ ((alloc b).bind free)) z ≠ M.out (Tree.ret Tick.tick) z := by
  obtain ⟨xy, t, pos, key, hx, hy⟩ := publish_shape tr ty ry e
  have ne : τ ≠ x := by rintro rfl; rw [key] at hx; cases hx
  have stale : ¬ Current w.val τ := by
    rintro ⟨U, a, last⟩
    cases key.symm.trans a
    have impossible := (last _ _ hy).2 t (by simp)
    exact pos.not_ge impossible
  let p := fun a => a = τ ∨ a = x
  have split : Join (w.val.filter p) (w.val.filter fun a => ¬ p a) w.val := Store.filter_join ..
  let h : WStore A (Val A) := ⟨_, w.wf.down split⟩
  let g : WStore A (Val A) := ⟨_, w.wf.down (join_comm split)⟩
  let P := View.zero.set y t
  let H := Hist.empty.add 0 (v, P)
  have view : h.val.val τ = some (.view View.zero) := (Store.filter_pos (p := p) (.inl rfl)).trans key
  have hist : h.val.val x = some (.hist H) := (Store.filter_pos (p := p) (.inr rfl)).trans hx
  have sc : SC h.val τ (Heap.single x v).val := by
    refine ⟨.zero, view, by simp [Heap.single_val, ne], fun i it => ?_⟩
    by_cases ix : i = x
    · subst i
      exact .inr ⟨v, H, P, by simp [Heap.single_val], hist, single_last v P, by simp [H]⟩
    exact .inl ⟨by simp [Heap.single_val, ix], Store.filter_neg (p := p) (by simp [p, it, ix])⟩
  refine ⟨stale, h, g, split, sc, fun z state => ?_⟩
  have a : z.val.val τ = some (.view View.zero) := state.elim (fun eq => eq ▸ view) (fun eq => eq ▸ key)
  have m : z.val.val x = some (.hist H) := state.elim (fun eq => eq ▸ hist) (fun eq => eq ▸ hx)
  have cur : AtLast z.val τ x := ⟨_, _, a, m, single_last v P⟩
  refine ⟨changes pos a m, fun eq => write_same a m v (out_eq_iff_refAt.mp eq).1, fun b c => ?_⟩
  exact ⟨fun eq => write_write cur b c (out_eq_iff_refAt.mp eq).2,
    fun eq => write_free cur b (out_eq_iff_refAt.mp eq).2,
    fun eq => alloc_write a b c (out_eq_iff_refAt.mp eq).1,
    fun eq => alloc_free a b (out_eq_iff_refAt.mp eq).1⟩

end SSA.SeparationComparison.Reachable.Proofs
