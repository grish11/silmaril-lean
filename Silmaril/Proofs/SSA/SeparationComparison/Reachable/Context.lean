module

public import Silmaril.SSA.SeparationComparison.Reachable.Defs
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Publish
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Probe

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.2–9.6.
See `NOTICES/KrishnaswamiSSA` for attribution and revision. -/

public section
namespace SSA.SeparationComparison.Reachable.Proofs
open Nom Machine RA SepAlg HeapLaws Silmaril.SSA.RARawTriples

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

open Silmaril.SSA.RAMovingFrame

variable {τ ρ x y : A} {v : Val A} {w k : WStore A (Val A)} {B : Finset A}

omit [Infinite A] in
theorem smul_probe (π : FinPerm A) (ht : π τ = τ) (y : A) (acq : Bool) (x : A) :
    π • probe τ y acq x = probe τ (π y) acq (π x) := by
  have rd : π • Tree.op (R := (raSig A (Val A)).R) (load τ y) = Tree.op (load τ (π y)) := by
    rw [Tree.smul_op]
    change Tree.op (R := (raSig A (Val A)).R) (load (π τ) (π y)) = _
    rw [ht]
  cases acq with
  | false => rw [probe_false, probe_false, rd]
  | true =>
    rw [probe_true, probe_true, Tree.smul_node]
    change Tree.node (load (π τ) (π x)) (fun _ => π • Tree.op (R := (raSig A (Val A)).R) (load τ y)) = _
    rw [ht, rd]

omit [Infinite A] in
theorem support_probe (τ y : A) (acq : Bool) :
    FunSupports (↑({τ, y} : Finset A) : Set A) (probe τ y acq) := by
  intro π fix x
  have ht : π τ = τ := fix _ (by simp)
  have hy : π y = y := fix _ (by simp)
  change π • probe τ y acq x = probe τ y acq (π x)
  rw [smul_probe π ht, hy]

omit [DecidableEq A] [Infinite A] in
private theorem program_eq (τ ρ y : A) (v : Val A) (acq : Bool) :
    (publish ρ y v).bind (probe τ y acq) =
      storeThen ρ y (.num 1) (Tree.node (⟨.alloc, (ρ, v)⟩ : (raSig A (Val A)).Act) (probe τ y acq)) := by
  simp only [publish_eq, storeThen, Tree.op, Tree.bind_node, Tree.ret_bind]

theorem context_values (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y) (v : Val A) (acq : Bool) (b : Val A) :
    (∃ B w, (raW A (Val A)).Exits ((publish ρ y v).bind (probe τ y acq)) (seed τ ρ y) B b w) ↔
      b = .num 1 ∨ (acq = false ∧ b = .num 0) := by
  constructor
  · rintro ⟨B, w, run⟩
    rw [program_eq] at run
    obtain ⟨_, _, _, _, s, more, _⟩ := exits_node run
    obtain ⟨rfl, t, pos, a, r, m⟩ := first_step tr ty ry s
    obtain ⟨_, _, _, _, s', done, _⟩ := exits_node more
    obtain ⟨x, rfl, ready⟩ := second_step pos a r m s'
    exact probe_bound ready done
  intro val
  obtain ⟨x, w, e⟩ := publish_exists tr ty ry v
  have ready := publish_shape tr ty ry e
  obtain ⟨k, tail⟩ := probe_exists ready val
  obtain ⟨xy, _, _, key, hx, _⟩ := ready
  have xt : x ≠ τ := by rintro rfl; rw [key] at hx; cases hx
  have apart : Disjoint ({x} : Finset A) {τ, y} := by simp [xt, xy]
  exact ⟨_, k, e.bind (support_probe τ y acq) apart tail⟩

theorem context_safe (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y) (v : Val A) (acq : Bool) :
    let M := raW A (Val A)
    let c := (publish ρ y v).bind (probe τ y acq)
    ¬ M.Faults c (seed τ ρ y) ∧ ¬ M.Diverges c (seed τ ρ y) := by
  rw [program_eq]
  constructor
  · intro fault
    rcases faults_node fault with err | ⟨_, _, _, s, f⟩
    · have key : (seed τ ρ y).val.val ρ = some (.view View.zero) := by simp [seed, start, initial]
      have hist : (seed τ ρ y).val.val y = some (.hist (Hist.empty.add 0 (.num 0, View.zero))) := by
        simp [seed, start, initial, Heap.single_val, ty.symm, ry.symm]
      exact sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨_, _, key, hist⟩) err
    obtain ⟨rfl, t, pos, a, r, m⟩ := first_step tr ty ry s
    rcases faults_node f with err | ⟨_, _, _, s', f'⟩
    · exact sub_step_ne_none.mpr (alloc_ne_none_iff.mpr ⟨_, r⟩) err
    obtain ⟨x, rfl, ready⟩ := second_step pos a r m s'
    exact (probe_safe ready acq).1 f'
  · intro div
    obtain ⟨_, _, _, s, more⟩ := diverges_node div
    obtain ⟨rfl, t, pos, a, r, m⟩ := first_step tr ty ry s
    obtain ⟨_, _, _, s', tail⟩ := diverges_node more
    obtain ⟨x, rfl, ready⟩ := second_step pos a r m s'
    exact (probe_safe ready acq).2 tail

-- Renaming a representative cannot change a number. Thus the stale
-- result also separates the nominal observations of the composed programs.
theorem stale_not_ref {f : Bool → Tree (raSig A (Val A)).R (Val A)}
    (values : ∀ acq b, (∃ B k, (raW A (Val A)).Exits (f acq) w B b k) ↔
      b = .num 1 ∨ (acq = false ∧ b = .num 0))
    (safe : ¬ (raW A (Val A)).Faults (f true) w) :
    ¬ (raW A (Val A)).RefAt (f false) (f true) w := by
  intro ref
  obtain ⟨B, w, e⟩ := (values false (.num 0)).mpr (.inr ⟨rfl, rfl⟩)
  have inc := (ref.resolve_left safe).2.1
  obtain ⟨N, b, k, run, eq⟩ := inc _ ⟨B, _, w, e, rfl⟩
  have one := (values true b).mp ⟨N, k, run⟩
  obtain rfl := one.resolve_right fun a => Bool.noConfusion a.1
  obtain ⟨π, renamed, _⟩ := Res.mk_eq_mk.mp eq
  have bad : Val.num (𝔸 := A) 0 = Val.num 1 := congrArg Prod.fst renamed
  cases bad

theorem context_not_refAt (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y) (v : Val A) :
    ¬ (raW A (Val A)).RefAt ((publish ρ y v).bind (probe τ y false))
      ((publish ρ y v).bind (probe τ y true)) (seed τ ρ y) :=
  stale_not_ref (context_values tr ty ry v) (context_safe tr ty ry v true).1

end SSA.SeparationComparison.Reachable.Proofs
