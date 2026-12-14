module

public import Silmaril.Semantics.BrookesRA.Ground.Defs

public section

namespace Silmaril.Semantics.BrookesRA.Proofs

variable {L V X Y : Type} {a b c d : View L} {μ ρ θ : Memory L V} {M : Model}
  {P : Behavior L V M X} {Q : Behavior L V M Y} {f : X → Behavior L V M Y} {x : X} {y : Y}

theorem idle_valid (h : WellFormed μ) (ha : down a μ) : Valid (idle a μ) := by
  refine ⟨by simp [idle], by simp [idle, h], by simp [idle], ha, ha, le_rfl, ?_⟩
  simp [own, idle]

theorem ret_hits (h : WellFormed μ) (ha : down a μ) (v : X) :
    Hits (ret (M := M) v) a μ a μ v := by
  exact Close.seed (idle_valid h ha) ⟨rfl, a, μ, rfl⟩

/-- Two successive memory transitions, allowing independent thread views. -/
theorem two_valid (h : Valid (segment a μ b ρ)) (k : Valid (segment d ρ c θ))
    (entry : a ≤ d) (exit : b ≤ c) :
    Valid ⟨a, [(μ, ρ), (ρ, θ)], c⟩ ∧ Valid (segment a μ c θ) := by
  have s := h.steps (μ, ρ) (by simp [segment])
  have t := k.steps (ρ, θ) (by simp [segment])
  have grow := le_trans h.grows exit
  have bounds (n : Message L V) (hn : (n ∈ ρ ∧ n ∉ μ) ∨ (n ∈ θ ∧ n ∉ ρ)) :
      a ≤ n.view ∧ n.view ≤ c ∧ a n.loc < n.time := by
    rcases hn with hn | hn
    · obtain ⟨lo, hi, lt⟩ := h.bounds n ⟨(μ, ρ), by simp [segment], hn⟩
      exact ⟨lo, hi.trans exit, lt⟩
    · obtain ⟨lo, hi, lt⟩ := k.bounds n ⟨(ρ, θ), by simp [segment], hn⟩
      exact ⟨entry.trans lo, hi, lt_of_le_of_lt (entry _) lt⟩
  constructor
  · refine ⟨by simp, by simpa using And.intro s t, by simp, h.initial, k.final, grow, ?_⟩
    intro n hn
    apply bounds n
    simpa [own] using hn
  · refine ⟨by simp [segment], ?_, by simp [segment], h.initial, k.final, grow, ?_⟩
    · simp only [segment, List.mem_singleton, forall_eq]
      exact ⟨s.1, t.2.1, s.2.2.trans t.2.2⟩
    · intro n hn
      have hx : n ∈ θ ∧ n ∉ μ := by simpa [own, segment] using hn
      apply bounds n
      by_cases hr : n ∈ ρ
      · exact .inl ⟨hr, hx.2⟩
      · exact .inr ⟨hx.1, hr⟩

theorem concrete_rule {s t : Frame L V} (h : M.hasConcrete) (r : Concrete s t) :
    rewrite M s t := by
  rcases h with rfl | rfl
  · exact .inr r
  · exact .inr (.inl r)

theorem bind_hits (m : M.hasConcrete) (h : Hits P a μ b ρ x) (k : Hits (f x) b ρ c θ y) :
    Hits (bind P f) a μ c θ y := by
  have s := P.valid h
  have t := (f x).valid k
  obtain ⟨v, w⟩ := two_valid s t s.grows t.grows
  have u : (bind P f).accepts ⟨a, [(μ, ρ), (ρ, θ)], c⟩ y :=
    .seed v ⟨_, _, x, h, k, le_rfl, rfl⟩
  exact (bind P f).stable u (concrete_rule m (.word (.mumble [] [] μ ρ θ))) w

/-- One admissible schedule. The right thread starts with the original
view in the extended memory and finishes caught up with the left. -/
theorem parallel_hits (m : M.hasConcrete) (h : Hits P a μ b ρ x) (k : Hits Q a ρ c θ y)
    (exit : b ≤ c) : Hits (parallel P Q) a μ c θ (x, y) := by
  have s := P.valid h
  obtain ⟨v, w⟩ := two_valid s (Q.valid k) le_rfl exit
  have inf : infAt μ a a a := ⟨s.initial, le_rfl, le_rfl, fun _ _ h _ => h⟩
  have sup : c = join b c := funext fun l => (max_eq_right (exit l)).symm
  have u : (parallel P Q).accepts ⟨a, [(μ, ρ), (ρ, θ)], c⟩ (x, y) :=
    .seed v ⟨_, _, h, k, .left _ (.right _ .nil), inf, sup⟩
  exact (parallel P Q).stable u (concrete_rule m (.word (.mumble [] [] μ ρ θ))) w

end Silmaril.Semantics.BrookesRA.Proofs
