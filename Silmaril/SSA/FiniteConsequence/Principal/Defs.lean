module

public import Silmaril.SSA.FiniteConsequence.Elgot

/-!
# Principal ideals in the relational Set model

New Silmaril work on the computation model of Neel Krishnaswami's
`ssa-v2`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence

universe u
variable {D A : Type u}

/-- Small sets are downward closed. -/
theorem Arrow.subset (f : Arrow D A) {X Y : Set D} (h : X ⊆ Y) (s : f.small Y) : f.small X :=
  ((f.union X Y).mp ((Set.union_eq_right.mpr h).symm ▸ s)).1

/-- The small sets are precisely the subsets of a fixed set. -/
def Arrow.Principal (f : Arrow D A) : Prop :=
  ∃ U : Set D, ∀ X, f.small X ↔ X ⊆ U

namespace Principal

abbrev Hom (D A : Type u) := {f : Arrow D A // f.Principal}

/-- Put a pointwise safety predicate alongside a relation. -/
def guard (r : D → Set A) (U : Set D) : Hom D A :=
  ⟨{ ret := r
     small X := X ⊆ U
     empty := Set.empty_subset U
     union _ _ := Set.union_subset_iff }, U, fun _ => Iff.rfl⟩

theorem small_iff (f : Hom D A) (X : Set D) : f.val.small X ↔ ∀ d ∈ X, f.val.small {d} := by
  obtain ⟨U, h⟩ := f.property
  simp only [h, Set.singleton_subset_iff]
  rfl

end Principal
end Silmaril.SSA.FiniteConsequence
