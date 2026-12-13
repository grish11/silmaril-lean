module

public import Silmaril.Prelude.Blob.Bytemuck.Defs

/-! Uniqueness and zero witnesses for packed images without a byte provider. -/

public section
namespace Silmaril.Proofs.Blob.Bytemuck
open Silmaril.Blob

universe u v
variable {S : Type u} {T : Type v} [Blob.Image S] [Blob.Image T] [Sized S] [Sized T]

private theorem joined_unique {P Q : Blob → Prop}
    (hp : ∀ {x y}, P x → P y → x = y) (hq : ∀ {x y}, Q x → Q y → x = y)
    {a b} (ha : Joined P Q a) (hb : Joined P Q b) : a = b := by
  obtain ⟨_, _, hx, hy, rfl⟩ := ha
  obtain ⟨_, _, hx', hy', rfl⟩ := hb
  rw [hp hx hx', hq hy hy']

theorem pairUnique [NoUninit S] [NoUninit T] : NoUninit (S × T) :=
  ⟨fun t => ⟨joined_unique (NoUninit.unique t.1).unique (NoUninit.unique t.2).unique⟩⟩

private theorem listUnique [NoUninit S] (xs : List S) : Blob.IsAtom xs := by
  induction xs with
  | nil => exact ⟨fun a b => a.trans b.symm⟩
  | cons x xs ih => exact ⟨joined_unique (NoUninit.unique x).unique ih.unique⟩

theorem vectorUnique [NoUninit S] (n : Nat) : NoUninit (Vector S n) :=
  ⟨fun xs => ⟨(listUnique xs.toList).unique⟩⟩

theorem pairZero [Zeroable S] [Zeroable T] : Zeroable (S × T) := by
  obtain ⟨a, ha⟩ := Zeroable.witness (S := S)
  obtain ⟨b, hb⟩ := Zeroable.witness (S := T)
  exact ⟨(a, b), _, _, ha, hb, (append_zero _ _).symm⟩

private theorem repeatZero (x : S) (hx : Blob.IsImage x (zero (width S))) (n : Nat) :
    sequenceImage (List.replicate n x) (zero (n * width S)) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [List.replicate_succ, Nat.succ_mul, Nat.add_comm]
    exact ⟨_, _, hx, ih, (append_zero _ _).symm⟩

theorem vectorZero [Zeroable S] (n : Nat) : Zeroable (Vector S n) := by
  obtain ⟨x, hx⟩ := Zeroable.witness (S := S)
  exact ⟨⟨(List.replicate n x).toArray, by simp⟩, repeatZero x hx n⟩

end Silmaril.Proofs.Blob.Bytemuck
