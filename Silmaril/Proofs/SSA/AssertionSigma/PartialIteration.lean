module

public import Silmaril.SSA.AssertionSigma.PartialIteration.Defs

/-! Openness of the iteration domain by finite approximation. -/

public section

namespace Silmaril.SSA.AssertionSigma.Dominance.Proofs

open CategoryTheory MonoidalCategory Opposite _root_.SSA

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B E : PSh C}

theorem graph_desc (p : A ⟶ D.lifting.obj E) (q : B ⟶ D.lifting.obj E) :
    D.graphEquiv _ _ (Distributive.desc p q) =
      (D.graphEquiv _ _ p).copair (D.graphEquiv _ _ q) := by
  ext i (x | y) z <;> rfl

variable [HasIteration D] (p : D.Map A (B ⊕ₒ A))

theorem approx_mono (i : C) : Monotone (fun n => (p.approx n).val i) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ => Set.empty_subset _
  | succ n ih =>
    rintro x y ⟨z | w, h, k⟩
    · exact ⟨.inl z, h, k⟩
    · exact ⟨.inr w, h, ih w k⟩

theorem reach_approx (i : C) (x : A.obj (op i)) (y : B.obj (op i)) :
    TypeModel.Reach (p.val i) x y ↔ ∃ n, y ∈ (p.approx n).val i x := by
  constructor
  · intro h
    induction h with
    | done a => exact ⟨1, .inl _, a, rfl⟩
    | step a _ ih =>
      obtain ⟨n, k⟩ := ih
      exact ⟨n + 1, .inr _, a, k⟩
  · rintro ⟨n, h⟩
    induction n generalizing x with
    | zero => exact h.elim
    | succ n ih =>
      obtain ⟨z | w, k, a⟩ := h
      · exact (show y = z from a).symm ▸ .done k
      · exact .step k (ih _ a)

omit [HasIteration D] in
theorem reach_le (q : D.Map A B) (i : C) (h : (p.unroll q).val i ≤ q.val i) :
    runs (p.val i) ≤ q.val i := by
  intro x y m
  induction m with
  | done a => exact h _ ⟨.inl _, a, rfl⟩
  | step a _ ih => exact h _ ⟨.inr _, a, ih⟩

theorem reach_single {i : C} {x : A.obj (op i)} {y z : B.obj (op i)}
    (h : TypeModel.Reach (p.val i) x y) (k : TypeModel.Reach (p.val i) x z) : y = z := by
  obtain ⟨n, a⟩ := (reach_approx p _ _ _).mp h
  obtain ⟨m, b⟩ := (reach_approx p _ _ _).mp k
  exact (p.approx (max n m)).single (approx_mono p i (le_max_left _ _) x a)
    (approx_mono p i (le_max_right _ _) x b)

theorem reach_restrict {i j : C} (f : j ⟶ i) {x : A.obj (op i)} {y : B.obj (op i)}
    (h : TypeModel.Reach (p.val i) x y) : TypeModel.Reach (p.val j) (A.map f.op x) (B.map f.op y) := by
  obtain ⟨n, a⟩ := (reach_approx p _ _ _).mp h
  exact (reach_approx p _ _ _).mpr ⟨n, (p.approx n).restrict f a⟩

theorem reach_open (r : PartialGraph A B) (hr : ∀ i, r.val i = runs (p.val i))
    {i : C} (x : A.obj (op i)) : D.Open (r.domain x) := by
  let s := fun n => (p.approx n).toPartialGraph.domain x
  have eq : r.domain x = ⨆ n, s n := by
    ext j f
    simp only [iSup, Sieve.sSup_apply, Set.mem_range]
    change (r.val j (A.map f.op x)).Nonempty ↔ _
    rw [hr j]
    constructor
    · rintro ⟨y, h⟩
      obtain ⟨n, k⟩ := (reach_approx p _ _ _).mp h
      exact ⟨s n, ⟨n, rfl⟩, y, k⟩
    · rintro ⟨_, ⟨n, rfl⟩, y, k⟩
      exact ⟨y, (reach_approx p _ _ _).mpr ⟨n, k⟩⟩
  rw [eq]
  exact HasIteration.chain s (fun _ _ h j _ ⟨y, k⟩ => ⟨y, approx_mono p j h _ k⟩)
    (fun n => (p.approx n).domain_open x)

end Silmaril.SSA.AssertionSigma.Dominance.Proofs
