module

public import Silmaril.SSA.RARelease.Traces.Defs

/-! The specification produces the very same plan, so closed bind
preserves inclusion even across interruptions during the releases. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open Traces

variable {n : ℕ} {V X Y : Type} {P Q : Beh n V X} {F G : X → Beh n V Y}
  {p q : Program n V X}

theorem close_mono {R} (inc : Incl P Q) : Incl (Close R P) (Close R Q) := by
  intro t x tr
  induction tr with
  | seed v h => exact .seed v (inc _ _ h)
  | step _ rule ok ih => exact .step ih rule ok

theorem bind_mono (inc : Incl P Q) (fg : ∀ x, Incl (F x) (G x)) :
    Incl (bind P F) (bind Q G) := by
  apply close_mono
  rintro _ _ ⟨s, u, x, a, b, le, rfl⟩
  exact ⟨s, u, x, inc _ _ a, fg _ _ _ b, le, rfl⟩

theorem lift_prefix (inc : RADKL.Included p q) : Incl (concrete p) (concrete q) := by
  apply bind_mono _ (fun _ _ _ h => h)
  rintro _ _ ⟨a, xs, w, rfl, h⟩
  exact ⟨a, xs, w, rfl, inc _ _ _ _ h⟩

theorem spaced_iff [Nom.Nominal ℕ V] [Nom.Nominal ℕ X] [Finite V] [Finite X] :
    (raW ℕ V).Refines (compile p) (compile q) (RADKL.compatible n V) ↔
    ∀ μ a h, RADKL.Represents (n := n) (spaced μ) μ a h → (raW ℕ V).RefAt (compile p) (compile q) h := by
  constructor
  · exact fun ref _ _ h rep => ref h ⟨_, _, _, rep⟩ _ _ (SepAlg.join_emp h)
  · intro testAll
    apply refines_iff.mpr
    intro μ a b z hm ha ev
    obtain ⟨h, rep⟩ := RADKL.represents_exists hm ha (spaced_ranks μ)
    exact test rep (testAll μ a h rep) ev

end SSA.RARelease.Proofs
