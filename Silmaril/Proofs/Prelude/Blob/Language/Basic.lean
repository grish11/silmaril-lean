module

public import Silmaril.Prelude.Blob.Language.Defs
import Init.Data.ByteArray.Lemmas

public section

namespace Silmaril.Proofs.Blob.Language

open BlobSet

theorem mul_assoc (s t u : BlobSet) : (s * t) * u = s * (t * u) := by
  apply BlobSet.ext
  intro z
  constructor
  · rintro ⟨_, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b ++ c, ha, ⟨b, c, hb, hc, rfl⟩, ByteArray.append_assoc.symm⟩
  · rintro ⟨a, _, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a ++ b, c, ⟨a, b, ha, hb, rfl⟩, hc, ByteArray.append_assoc⟩

theorem star_unfold (s : BlobSet) : s.star = 1 ∪ (s * s.star) := by
  apply BlobSet.ext
  intro z
  constructor
  · intro h
    cases h with
    | nil => exact Or.inl rfl
    | cons hx hy => exact Or.inr ⟨_, _, hx, hy, rfl⟩
  · rintro (h | ⟨_, _, hx, hy, rfl⟩)
    · exact (mem_one z).mp h ▸ Repeats.nil
    · exact Repeats.cons hx hy

theorem star_le (s t : BlobSet) (h₀ : 1 ≤ t) (hs : s * t ≤ t) : s.star ≤ t := by
  intro x hx
  induction hx with
  | nil => exact h₀ rfl
  | cons hx _ ih => exact hs ⟨_, _, hx, ih, rfl⟩

end Silmaril.Proofs.Blob.Language
