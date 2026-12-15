module

public import Silmaril.Prelude.Layout.Alignment.Defs
public import Silmaril.Prelude.OffsetSet.Placement.Thms

/-! # Orders and rounding for positive alignments -/

@[expose] public section
namespace Silmaril

namespace Alignment

@[ext] theorem ext {a b : Alignment} (h : a.val = b.val) : a = b := by
  cases a; cases b; simpa using h

instance : PartialOrder Alignment where
  le := (· ≤ ·)
  le_refl _ := Nat.dvd_refl _
  le_trans _ _ _ := Nat.dvd_trans
  le_antisymm _ _ h g := ext (Nat.dvd_antisymm h g)

theorem le_iff_dvd (a b : Alignment) : a ≤ b ↔ a.val ∣ b.val := Iff.rfl

/-- Divisibility exactly characterizes implication between offset constraints. -/
theorem le_iff_aligned (a b : Alignment) : a ≤ b ↔ ∀ n, b.Aligned n → a.Aligned n :=
  ⟨fun h _ hn => Nat.dvd_trans h hn, fun h => h b.val (Nat.dvd_refl _)⟩

theorem join_le_iff (a b c : Alignment) : a.join b ≤ c ↔ a ≤ c ∧ b ≤ c :=
  Nat.lcm_dvd_iff

@[simp] theorem ofNat?_val (a : Alignment) : ofNat? a.val = some a := by
  simp [ofNat?, a.positive]

theorem le_alignUp (a : Alignment) (n : Nat) : n ≤ a.alignUp n :=
  OffsetSet.Placement.le_alignUp n a.positive

theorem aligned_alignUp (a : Alignment) (n : Nat) : a.Aligned (a.alignUp n) :=
  OffsetSet.Placement.dvd_alignUp n a.val

/-- Rounding gives the least admissible offset at or beyond the cursor. -/
theorem alignUp_le (a : Alignment) {n k : Nat} (h : n ≤ k) (hk : a.Aligned k) :
    a.alignUp n ≤ k :=
  OffsetSet.Placement.alignUp_le a.positive h hk

@[simp] theorem alignUp_eq_self (a : Alignment) (n : Nat) :
    a.alignUp n = n ↔ a.Aligned n :=
  ⟨fun h => h ▸ a.aligned_alignUp n,
    fun h => Nat.le_antisymm (a.alignUp_le le_rfl h) (a.le_alignUp n)⟩

end Alignment

namespace Alignment2

instance : LinearOrder Alignment2 := LinearOrder.lift' log2 fun a b h => by
  cases a; cases b; simpa using h

theorem le_iff_dvd (a b : Alignment2) : a ≤ b ↔ a.val ∣ b.val :=
  (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).symm

theorem toAlignment_le (a b : Alignment2) : a.toAlignment ≤ b.toAlignment ↔ a ≤ b :=
  (le_iff_dvd a b).symm

@[simp] theorem ofNat?_val (a : Alignment2) : ofNat? a.val = some a := by
  simp [ofNat?, val, Nat.log2_two_pow]

theorem ofNat?_eq_some (n : Nat) (a : Alignment2) : ofNat? n = some a ↔ n = a.val := by
  refine ⟨?_, fun h => h ▸ ofNat?_val a⟩
  intro h; unfold ofNat? at h; split at h <;> cases h; exact Eq.symm ‹_›

end Alignment2
end Silmaril
