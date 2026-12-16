module

public import Mathlib.Algebra.Group.Action.Pi
public import Silmaril.SSA.NominalResumptions.Existence
import Silmaril.Proofs.SSA.NominalResumptions.Words

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open scoped Pointwise

namespace Early
variable {A : Type} [DecidableEq A] (H : NomSet A)

/-- Represent finite frame sequences by lists. The legality conditions
exclude empty words at exits and in divergence and coverage. -/
def Word := List H.carrier

theorem word_supported (w : List H.carrier) :
    ∃ B : Finset A, ∀ π : FinPerm A, (∀ a ∈ (B : Set A), π a = a) → w.map (π • ·) = w :=
  Proofs.word_supported H w

instance : Nominal A (Word H) where
  smul π w := List.map (π • ·) w
  one_smul w := by
    change List.map _ w = w
    unfold Word at w
    simp
  mul_smul π σ w := by
    change List.map _ w = List.map _ (List.map _ w)
    unfold Word at w
    simp [Function.comp_def, mul_smul]
  exists_supports w := word_supported H w

/-- Metadata may contain infinite sequences without finite support.
Only the entire family is required to have finite support. -/
abbrev InfiniteWord := ℕ → H.carrier
abbrev Slot := H.carrier × Word H
abbrev RawMeta := Set H.carrier × Set (Slot H) × Set (Slot H) × Set (H.carrier × InfiniteWord H)


def Meta := {d : RawMeta H // ∃ B : Finset A, Supports (↑B : Set A) d}

instance : Nominal A (Meta H) where
  smul π d := ⟨π • d.val, by
    obtain ⟨s, hs⟩ := d.property
    exact ⟨s.map π.toEmbedding, by rw [Finset.coe_map]; exact hs.smul π⟩⟩
  one_smul d := Subtype.ext (one_smul _ d.val)
  mul_smul π σ d := Subtype.ext (mul_smul π σ d.val)
  exists_supports d := by
    obtain ⟨s, hs⟩ := d.property
    exact ⟨s, fun π h => Subtype.ext (hs π h)⟩

end Early

end Silmaril.SSA.NominalResumptions
