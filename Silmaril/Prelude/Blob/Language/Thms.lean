module

public import Silmaril.Prelude.Blob.Language.Defs
public import Silmaril.Prelude.Blob.Algebra.Thms
import Silmaril.Proofs.Prelude.Blob.Language.Basic
import Init.Data.ByteArray.Lemmas

/-! # Language inclusion, concatenation and finite iteration -/

public section

namespace Silmaril.BlobSet

instance : Blob.NoImage (∅ : BlobSet) := ⟨fun _ h => h⟩
instance : Blob.CanonImage (1 : BlobSet) Blob.empty := Blob.canonImage_toBlobSet Blob.empty

theorem le_refl (s : BlobSet) : s ≤ s := fun _ hx => hx
theorem le_trans {s t u : BlobSet} (h : s ≤ t) (k : t ≤ u) : s ≤ u := fun _ hx => k (h hx)
theorem le_antisymm {s t : BlobSet} (h : s ≤ t) (k : t ≤ s) : s = t :=
  ext fun _ => ⟨fun e => h e, fun e => k e⟩

theorem empty_le (s : BlobSet) : ∅ ≤ s := fun _ h => h.elim

theorem union_le_iff (s t u : BlobSet) : s ∪ t ≤ u ↔ s ≤ u ∧ t ≤ u :=
  ⟨fun h => ⟨fun _ k => h (Or.inl k), fun _ k => h (Or.inr k)⟩,
    fun ⟨h, k⟩ _ hx => hx.elim (fun e => h e) (fun e => k e)⟩

theorem mul_mono {s t u v : BlobSet} (h : s ≤ u) (k : t ≤ v) : s * t ≤ u * v :=
  fun _ ⟨a, b, ha, hb, e⟩ => ⟨a, b, h ha, k hb, e⟩

theorem mul_assoc (s t u : BlobSet) : (s * t) * u = s * (t * u) :=
  Proofs.Blob.Language.mul_assoc s t u

@[simp] theorem one_mul (s : BlobSet) : 1 * s = s := by
  apply ext; intro x; simp [mem_mul]

@[simp] theorem mul_one (s : BlobSet) : s * 1 = s := by
  apply ext; intro x; simp [mem_mul]

@[simp] theorem empty_mul (s : BlobSet) : ∅ * s = ∅ := by
  apply ext; intro x; simp [mem_mul]

@[simp] theorem mul_empty (s : BlobSet) : s * ∅ = ∅ := by
  apply ext; intro x; simp [mem_mul]

theorem mul_union (s t u : BlobSet) : s * (t ∪ u) = (s * t) ∪ (s * u) := by
  apply ext; intro x; simp only [mem_mul, mem_union]; grind

theorem union_mul (s t u : BlobSet) : (s ∪ t) * u = (s * u) ∪ (t * u) := by
  apply ext; intro x; simp only [mem_mul, mem_union]; grind

theorem one_le_star (s : BlobSet) : 1 ≤ s.star :=
  fun x h => (mem_one x).mp h ▸ Repeats.nil

theorem le_star (s : BlobSet) : s ≤ s.star := by
  intro x hx
  change Repeats s x
  simpa using Repeats.cons hx .nil

theorem star_unfold (s : BlobSet) : s.star = 1 ∪ (s * s.star) :=
  Proofs.Blob.Language.star_unfold s

/-- Finite iteration is the least language closed under these two rules. -/
theorem star_le (s t : BlobSet) (h₀ : 1 ≤ t) (hs : s * t ≤ t) : s.star ≤ t :=
  Proofs.Blob.Language.star_le s t h₀ hs

@[simp] theorem star_empty : star ∅ = 1 := by
  rw [star_unfold, empty_mul]
  apply ext; intro x; simp

end Silmaril.BlobSet

namespace Silmaril.Blob

@[simp] theorem toBlobSet_one : (1 : Blob).toBlobSet = 1 := rfl

theorem toBlobSet_mul (a b : Blob) : (a * b).toBlobSet = a.toBlobSet * b.toBlobSet := by
  apply BlobSet.ext
  intro x
  simp [BlobSet.mem_mul, mul_eq_append]

end Silmaril.Blob
