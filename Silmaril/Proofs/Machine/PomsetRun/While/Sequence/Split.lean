module

public import Silmaril.Machine.PomsetRun.While.Infinite.Thms
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact sequencing of an infinite schedule on a fixed path -/

public section

namespace Silmaril.Machine.PomsetRun.While.Sequence.Proofs

open Semantics Semantics.Pomset.While

universe u v w x y

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x} {M : Model S A L O}
variable {C D : Language.{y} L} {P Q : Pomset.{y} L} {a : ℕ → A} {path : ℕ → S}

/-- In a schedule of a concatenation with finite left, the first right
occurrence separates the two index sets. -/
private theorem cut {α β : Type y} [Finite α] (e : ℕ ≃ α ⊕ β)
    (ordered : ∀ i j, e.symm (.inl i) < e.symm (.inr j)) :
    ∃ (n : ℕ) (f : Fin n ≃ α) (g : ℕ ≃ β),
      (∀ i, e i.val = .inl (f i)) ∧ ∀ j, e (n + j) = .inr (g j) := by
  classical
  have ex : ∃ k, ∃ j, e k = .inr j := by
    by_contra hn
    have left (k) : ∃ i, e k = .inl i := by
      cases he : e k with
      | inl i => exact ⟨i, rfl⟩
      | inr j => exact (hn ⟨k, j, he⟩).elim
    choose l hl using left
    have hi : Function.Injective l := fun i j hij => e.injective (by rw [hl i, hl j, hij])
    exact @not_finite ℕ _ (Finite.of_injective l hi)
  let n := Nat.find ex
  obtain ⟨b, hb⟩ := Nat.find_spec ex
  have small (i : α) : e.symm (.inl i) < n := by
    simpa only [← hb, Equiv.symm_apply_apply] using ordered i b
  have large (j : β) : n ≤ e.symm (.inr j) := Nat.find_min' ex ⟨j, e.apply_symm_apply _⟩
  have left (k : Fin n) : ∃ i : α, e k.val = .inl i := by
    cases he : e k.val with
    | inl i => exact ⟨i, rfl⟩
    | inr j => exact (Nat.find_min ex k.isLt ⟨j, he⟩).elim
  have right (k : ℕ) : ∃ j : β, e (n + k) = .inr j := by
    cases he : e (n + k) with
    | inl i =>
      have := small i
      rw [← he, e.symm_apply_apply] at this
      omega
    | inr j => exact ⟨j, rfl⟩
  choose l hl using left
  choose r hr using right
  have bl : Function.Bijective l := by
    constructor
    · intro i j hij; exact Fin.ext (e.injective (by rw [hl i, hl j, hij]))
    · intro i
      refine ⟨⟨_, small i⟩, Sum.inl.inj (β := β) ?_⟩
      exact (hl ⟨_, small i⟩).symm.trans (e.apply_symm_apply _)
  have br : Function.Bijective r := by
    constructor
    · intro i j hij
      exact Nat.add_left_cancel (e.injective ((hr i).trans (hij ▸ (hr j).symm)))
    · intro j
      refine ⟨e.symm (.inr j) - n, Sum.inr.inj (α := α) ?_⟩
      rw [← hr, Nat.add_sub_of_le (large j), e.apply_symm_apply]
  exact ⟨n, Equiv.ofBijective l bl, Equiv.ofBijective r br, hl, hr⟩

private theorem prefix_iff (n : ℕ) :
    P.IsLinearization (List.ofFn fun i : Fin n => M.label (a i.val)) ↔
      ∃ f : Fin n ≃ P.E, (∀ i, P.label (f i) = M.label (a i.val)) ∧
        ∀ i j, P.lt (f i) (f j) → i < j := by
  let eqv := finCongr (List.length_ofFn (f := fun i : Fin n => M.label (a i.val)))
  constructor
  · rintro ⟨f, hl, ho⟩
    refine ⟨eqv.symm.trans f, ?_, fun i j h => ho _ _ h⟩
    intro i
    simpa [eqv] using hl (eqv.symm i)
  · rintro ⟨f, hl, ho⟩
    refine ⟨eqv.trans f, ?_, fun i j h => ho _ _ h⟩
    intro i
    simpa [eqv] using hl (eqv i)

/-- Infinite left with a selected (discarded) right, or a finite left
scheduled on the given prefix followed by an infinite right on the tail.
The cut counts actions, including silent ones. It may be zero. -/
theorem runsForever_seq_iff :
    RunsForever M (seq C D) a path ↔
      (RunsForever M C a path ∧ D.Nonempty) ∨
      ∃ n, (∃ P ∈ C, P.IsLinearization (List.ofFn fun i : Fin n => M.label (a i.val))) ∧
        (∀ i < n, M.lts.Tr (path i) (a i) (path (i + 1))) ∧
        RunsForever M D (fun i => a (n + i)) (fun i => path (n + i)) := by
  constructor
  · rintro ⟨_, ⟨P, hp, Q, hq, rfl⟩, e, r⟩
    by_cases hf : Finite P.E
    · right
      let E := Pomset.seqOfFinite P Q hf
      let t : ℕ ≃ P.E ⊕ Q.E := e.trans E.symm.toRefinement.toEquiv.symm
      have h : OmegaRun M (P.concat Q) t a path :=
        r.of_refinement E.symm.toRefinement
      have order (i : P.E) (j : Q.E) : t.symm (.inl i) < t.symm (.inr j) := by
        apply h.ordered
        erw [t.apply_symm_apply, t.apply_symm_apply]
        exact True.intro
      obtain ⟨n, f, g, hl, hr⟩ := cut t order
      refine ⟨n, ⟨P, hp, (prefix_iff n).mpr ⟨f, ?_, ?_⟩⟩,
        fun i _ => h.steps i, Q, hq, g, ?_, ?_, fun i => h.steps (n + i)⟩
      · intro i
        have hi := h.labels i.val
        erw [hl] at hi
        exact hi
      · intro i j hij
        apply h.ordered i.val j.val
        erw [hl, hl]
        exact hij
      · intro i j hij
        have lt := h.ordered (n + i) (n + j) (by erw [hr, hr]; exact hij)
        omega
      · intro i
        have hi := h.labels (n + i)
        erw [hr] at hi
        exact hi
    · exact .inl ⟨⟨P, hp, _, r.of_refinement (Pomset.seqOfInfinite P Q hf).symm.toRefinement⟩, Q, hq⟩
  · rintro (⟨h, hd⟩ | ⟨n, ⟨P, hp, lin⟩, hs, Q, hq, g, r⟩)
    · exact Infinite.runsForever_seq_left h hd
    · obtain ⟨f, hl, ho⟩ := (prefix_iff n).mp lin
      let t := (finSumNatEquiv n).symm.trans (Equiv.sumCongr f g)
      have left (i : Fin n) : t i.val = .inl (f i) := by simp [t, i.isLt]
      have right (i : ℕ) : t (n + i) = .inr (g i) := by simp [t]
      have casesTime (i : ℕ) : (∃ k : Fin n, i = k.val) ∨ ∃ k, i = n + k := by
        by_cases hi : i < n
        · exact .inl ⟨⟨i, hi⟩, rfl⟩
        · exact .inr ⟨i - n, by omega⟩
      have h : OmegaRun M (P.concat Q) t a path := by
        constructor
        · intro i j hij
          rcases casesTime i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
            rcases casesTime j with ⟨l, rfl⟩ | ⟨l, rfl⟩
          · erw [left, left] at hij; exact ho _ _ hij
          · omega
          · erw [right, left] at hij; exact False.elim hij
          · erw [right, right] at hij; exact Nat.add_lt_add_left (r.ordered _ _ hij) n
        · intro i
          rcases casesTime i with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · erw [left]; exact hl _
          · erw [right]; exact r.labels _
        · intro i
          rcases casesTime i with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact hs _ k.isLt
          · exact r.steps k
      exact ⟨_, ⟨P, hp, Q, hq, rfl⟩, _, h.of_refinement (Pomset.seqOfFinite P Q lin.finite).toRefinement⟩

/-- A bounded loop unrolling can already contain an infinite execution.
The selected continuation supplies no occurrences after the infinite body. -/
theorem runsForever_unroll_succ {g : Bool → Language.{y} L} {n k : ℕ}
    (hb : P ∈ g true) (hl : P.IsLinearization (List.ofFn fun i : Fin n => M.label (a i.val)))
    (hs : ∀ i < n, M.lts.Tr (path i) (a i) (path (i + 1)))
    (hr : RunsForever M C (fun i => a (n + i)) (fun i => path (n + i)))
    (ht : (unroll g C k).Nonempty) :
    RunsForever M (unroll g C (k + 1)) a path := by
  exact runsForever_seq_iff.mpr
    (.inr ⟨n, ⟨P, hb, hl⟩, hs, Infinite.runsForever_seq_left hr ht⟩)

end Silmaril.Machine.PomsetRun.While.Sequence.Proofs
