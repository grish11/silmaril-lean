module

public import Silmaril.Prelude.Blob.Order.Defs
public import Silmaril.Prelude.Blob.Algebra.Thms

/-! # Lexical comparison through the exact byte representation -/

public section

namespace Silmaril.Blob

theorem lt_iff (a b : Blob) : a < b ↔ a.out < b.out := Iff.rfl
theorem le_iff (a b : Blob) : a ≤ b ↔ a.out ≤ b.out := Iff.rfl

@[simp] theorem ofBytes_lt (a b : ByteArray) : ofBytes a < ofBytes b ↔ a < b := by
  simp [lt_iff]

theorem compare_eq (a b : Blob) : compare a b = compare a.out b.out := rfl
theorem compare_eq_lt (a b : Blob) : compare a b = .lt ↔ a < b :=
  Std.compare_eq_lt (a := a.out) (b := b.out)

theorem compare_eq_eq (a b : Blob) : compare a b = .eq ↔ a = b := by
  rw [compare_eq, Std.compare_eq_eq, beq_iff_eq]
  exact ⟨out_inj, congrArg out⟩

theorem le_refl (a : Blob) : a ≤ a := Std.le_refl a.out
theorem le_total (a b : Blob) : a ≤ b ∨ b ≤ a := Std.le_total (a := a.out) (b := b.out)
theorem le_trans {a b c : Blob} (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  Std.le_trans (a := a.out) (b := b.out) (c := c.out) h k
theorem le_antisymm {a b : Blob} (h : a ≤ b) (k : b ≤ a) : a = b :=
  out_inj (Std.le_antisymm h k)
theorem lt_iff_le_not_ge (a b : Blob) : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  Std.lt_iff_le_and_not_ge (a := a.out) (b := b.out)

/-- A proper prefix sorts first, even when the next byte is zero. -/
theorem lt_append (a b : Blob) (h : 0 < length b) : a < a ++ b := by
  rw [lt_iff, out_append, ByteArray.lt_iff_not_extract_lt_of_size_lt (by simpa [length] using h)]
  rw [ByteArray.extract_append_eq_left rfl]
  exact Std.lt_irrefl (a := a.out)

end Silmaril.Blob
