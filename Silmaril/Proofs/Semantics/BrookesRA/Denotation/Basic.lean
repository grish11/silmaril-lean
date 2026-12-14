module

public import Silmaril.Semantics.BrookesRA.Denotation.Defs

public section

namespace Silmaril.Semantics.BrookesRA.Proofs

variable {L V X Y : Type} {M : Model} {P P' : Behavior L V M X}
  {Q Q' : Behavior L V M Y} {f g : X → Behavior L V M Y}

theorem bind_mono (hp : included P P') (hf : ∀ x, included (f x) (g x)) :
    included (bind P f) (bind P' g) := by
  intro u y h
  apply close_mono (fun _ _ r => r) _ h
  rintro _ ⟨s, t, x, hs, ht, le, eq⟩
  exact ⟨s, t, x, hp _ _ hs, hf x _ _ ht, le, eq⟩

theorem parallel_mono (hp : included P P') (hq : included Q Q') :
    included (parallel P Q) (parallel P' Q') := by
  intro u z h
  apply close_mono (fun _ _ r => r) _ h
  rintro _ ⟨s, t, hs, ht, rest⟩
  exact ⟨s, t, hp _ _ hs, hq _ _ ht, rest⟩

/-- An operational acquire of a visible release is admitted even though
the denotational seed reads only at the current pointer. -/
theorem acquire [Countable V] {μ : Memory L V} {a : View L} {n : Message L V}
    (h : WellFormed μ) (ha : down a μ) (hn : n ∈ μ) (visible : a n.loc ≤ n.time)
    (φ : V → Option V) (ro : φ n.val = none) :
    (rmw (M := .concrete) n.loc φ).accepts ⟨a, [(μ, μ)], join a n.view⟩ n.val := by
  let b := join a n.view
  have hb := join_down ha (h.causal n hn)
  have hab : a ≤ b := fun _ => le_max_left _ _
  have valid (c : View L) (hc : down c μ) (le : c ≤ b) : Valid ⟨c, [(μ, μ)], b⟩ := by
    refine ⟨by simp, by simp [h], by simp, hc, hb, le, ?_⟩
    simp [own]
  have hp : points b n := max_eq_right visible
  have seed : rmwSeed n.loc φ (idle b μ) n.val :=
    ⟨b, μ, n, hn, rfl, hp, rfl, by simp [ro]⟩
  exact Close.step (.seed (valid b hb le_rfl) seed)
    (.inr (.rewind hab)) (valid a ha hab)

end Silmaril.Semantics.BrookesRA.Proofs
