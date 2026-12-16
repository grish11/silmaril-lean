module

public import Silmaril.SSA.SeparationComparison.Reachable.Defs
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Setup
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Context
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

omit [DecidableEq A] [Infinite A] in
private theorem expand (τ : A) (v : Val A) (acq : Bool) :
    program τ v acq = Tree.node (newCell τ) fun y =>
      Tree.node (newPeer τ) fun ρ => (publish ρ y v).bind (probe τ y acq) := by
  simp only [program, setup, two, Tree.op, Tree.bind_node, Tree.ret_bind]

private theorem supported (τ : A) (v : Val A) (acq : Bool) :
    FunSupports (↑(insert τ (supp (𝔸 := A) v)) : Set A)
      (fun p : A × A => (publish p.2 p.1 v).bind (probe τ p.1 acq)) := by
  rintro π fix ⟨y, ρ⟩
  have ht : π τ = τ := fix _ (by simp)
  have hv : π • v = v := supp_supports v π fun a ha => fix a (by simp [ha])
  have pre : π • publish ρ y v = publish (π ρ) (π y) v := by
    rw [publish_eq, publish_eq, storeThen, Tree.smul_node]
    change storeThen (π ρ) (π y) (.num 1)
      (π • Tree.op (R := (raSig A (Val A)).R) (⟨.alloc, (ρ, v)⟩ : (raSig A (Val A)).Act)) = _
    rw [Tree.smul_op]
    change storeThen (π ρ) (π y) (.num 1)
      (Tree.op (⟨.alloc, (π ρ, π • v)⟩ : (raSig A (Val A)).Act)) = _
    rw [hv]
  change π • (publish ρ y v).bind (probe τ y acq) = (publish (π ρ) (π y) v).bind (probe τ (π y) acq)
  rw [Tree.smul_bind, pre]
  congr 1
  funext x
  change π • probe τ y acq (π⁻¹ x) = _
  rw [smul_probe π ht, FinPerm.apply_inv_self]

theorem program_values (τ : A) (v : Val A) (acq : Bool) (b : Val A) :
    (∃ B w, (raW A (Val A)).Exits (program τ v acq) (start {τ} Heap.empty) B b w) ↔
      b = .num 1 ∨ (acq = false ∧ b = .num 0) := by
  constructor
  · rintro ⟨B, w, e⟩
    rw [expand] at e
    obtain ⟨_, _, _, _, s, more, _⟩ := exits_node e
    obtain ⟨y, ty, rfl, rfl⟩ := opened s
    obtain ⟨_, _, _, _, r, tail, _⟩ := exits_node more
    obtain ⟨ρ, tr, ry, rfl, rfl⟩ := copied ty r
    exact (context_values tr ty ry v acq b).mp ⟨_, _, tail⟩
  intro val
  obtain ⟨y, ρ, tr, ty, ry, apart, run⟩ := setup_exists τ (insert τ (supp v))
  obtain ⟨B, w, e⟩ := (context_values tr ty ry v acq b).mpr val
  exact ⟨_, _, run.bind (supported τ v acq) apart e⟩

theorem program_safe (τ : A) (v : Val A) (acq : Bool) :
    let M := raW A (Val A)
    ¬ M.Faults (program τ v acq) (start {τ} Heap.empty) ∧
      ¬ M.Diverges (program τ v acq) (start {τ} Heap.empty) := by
  rw [expand]
  constructor
  · intro fault
    rcases faults_node fault with err | ⟨_, _, _, s, f⟩
    · have k : (start {τ} Heap.empty).val.val τ = some (.view View.zero) := by simp [start, initial]
      exact sub_step_ne_none.mpr (alloc_ne_none_iff.mpr ⟨_, k⟩) err
    obtain ⟨y, ty, rfl, rfl⟩ := opened s
    rcases faults_node f with err | ⟨_, _, _, r, f'⟩
    · have k : (start {τ} (Heap.single y (.num 0))).val.val τ = some (.view View.zero) := by
        simp [start, initial]
      exact sub_step_ne_none.mpr (fork_ne_none_iff.mpr ⟨_, k⟩) err
    obtain ⟨ρ, tr, ry, rfl, rfl⟩ := copied ty r
    exact (context_safe tr ty ry v acq).1 f'
  · intro div
    obtain ⟨_, _, _, s, more⟩ := diverges_node div
    obtain ⟨y, ty, rfl, rfl⟩ := opened s
    obtain ⟨_, _, _, r, tail⟩ := diverges_node more
    obtain ⟨ρ, tr, ry, rfl, rfl⟩ := copied ty r
    exact (context_safe tr ty ry v acq).2 tail

theorem program_not_refAt (τ : A) (v : Val A) :
    ¬ (raW A (Val A)).RefAt (program τ v false) (program τ v true) (start {τ} Heap.empty) :=
  stale_not_ref (program_values τ v) (program_safe τ v true).1

-- Keep the actual representatives of the prefix, choosing them apart from
-- the continuation so that both programs reach exactly the same store.
private theorem continueAt {R : Type} [Nominal A R] {a : Tree (raSig A (Val A)).R R}
    {n : Finset A} {f : R → Tree (raSig A (Val A)).R X} {r : R}
    (hf : FunSupports (↑n : Set A) f) (e : (raW A (Val A)).Exits a w B r k)
    (apart : Disjoint B n) {d : Tree (raSig A (Val A)).R X} {l : WStore A (Val A)}
    (tail : (raW A (Val A)).Reaches (f r) k d l) : (raW A (Val A)).Reaches (a.bind f) w d l := by
  induction e with
  | ret => rw [Tree.ret_bind]; exact tail
  | step s _ ih =>
    exact .step (s.bind hf (apart.mono_left Finset.subset_union_left))
      (ih (apart.mono_left Finset.subset_union_right) tail)

theorem program_reaches (τ : A) (v : Val A) :
    let M := raW A (Val A)
    ∃ y ρ x w, τ ≠ ρ ∧ τ ≠ y ∧ ρ ≠ y ∧
      M.Exits (publish ρ y v) (seed τ ρ y) {x} x w ∧
      ∀ acq, M.Reaches (program τ v acq) (start {τ} Heap.empty) (probe τ y acq x) w := by
  obtain ⟨y, ρ, tr, ty, ry, apart, setupRun⟩ := setup_exists τ (insert τ (supp v))
  obtain ⟨x, w, pub⟩ := publish_exists tr ty ry v
  obtain ⟨xy, _, _, key, hx, _⟩ := publish_shape tr ty ry pub
  have xt : x ≠ τ := by rintro rfl; rw [key] at hx; cases hx
  refine ⟨y, ρ, x, w, tr, ty, ry, pub, fun acq => ?_⟩
  exact continueAt (supported τ v acq) setupRun apart
    (continueAt (support_probe τ y acq) pub (by simp [xt, xy]) (.refl ..))

end SSA.SeparationComparison.Reachable.Proofs
