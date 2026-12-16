module

public import Silmaril.Proofs.SSA.RADKL.Trace

/-! Congruence and the two unused-read transformations within the fragment. -/

@[expose] public section

namespace SSA.RADKL.Proofs

variable {n : ℕ} {V X Y : Type} {μ : Mem n V} {a b : View n}
  {p q : Code n V X} {f g : X → Code n V Y} {r : Y}

theorem eval_bind : Eval μ (p.bind f) a b r ↔
    ∃ c x, Eval μ p a c x ∧ Eval μ (f x) c b r := by
  induction p generalizing a with
  | ret x =>
    refine ⟨fun run => ⟨a, x, .ret, run⟩, ?_⟩
    rintro ⟨_, _, ev, run⟩; cases ev; exact run
  | ask i k ih =>
    constructor
    · intro run
      cases run with
      | ask m hit key can next =>
        obtain ⟨c, x, ev, rest⟩ := (ih m.val).mp next
        exact ⟨c, x, .ask m hit key can ev, rest⟩
    · rintro ⟨c, x, ev, rest⟩
      cases ev with
      | ask m hit key can next =>
        exact .ask m hit key can ((ih m.val).mpr ⟨c, x, next, rest⟩)

theorem bind_included (pq : Included p q) (fg : ∀ x, Included (f x) (g x)) :
    Included (p.bind f) (q.bind g) := by
  apply included_iff.mpr
  intro μ a b r hm ha ev
  obtain ⟨c, x, first, rest⟩ := eval_bind.mp ev
  obtain ⟨d, run, low⟩ := included_iff.mp pq μ a c x hm ha first
  obtain ⟨u, next, up⟩ := earlier rest hm (finish first hm ha).1 low
  obtain ⟨z, last, le⟩ := included_iff.mp (fg x) μ d u r hm (finish run hm ha).1 next
  exact ⟨z, eval_bind.mpr ⟨d, x, run, last⟩, le.trans up⟩

theorem unused (i : Fin n) (p : Code n V X) :
    Included (.ask i fun _ => p) p ∧ Included p (.ask i fun _ => p) := by
  constructor
  · apply included_iff.mpr
    intro μ a b r hm ha ev
    cases ev with
    | ask m hit key can next =>
      exact earlier next hm (down_sup ha (hm.causal m hit)) le_sup_left
  · apply included_iff.mpr
    intro μ a b r _ ha ev
    obtain ⟨m, hit, key, time, low⟩ := ha i
    exact ⟨b, .ask m hit key time.ge (by rwa [sup_eq_left.mpr low]), le_rfl⟩

end SSA.RADKL.Proofs
