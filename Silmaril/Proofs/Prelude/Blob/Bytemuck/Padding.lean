module

public import Silmaril.Prelude.Blob.Bytemuck.Defs
import Init.Data.ByteArray.Lemmas

/-! A byte position varies exactly when it varies within the field at that position.
The independent choices in `Joined` allow the other field to stay fixed. -/

public section
namespace Silmaril.Proofs.Blob.Bytemuck
open Silmaril.Blob

private def varies (P : Blob → Prop) (i : Nat) : Prop :=
  ∃ a b, P a ∧ P b ∧ a.out[i]? ≠ b.out[i]?

private theorem lookup (x y : Blob) (i : Nat) :
    (append x y).out[i]? = if i < length x then x.out[i]? else y.out[i - length x]? := by
  simp only [append, ofBytes, Erased.out_mk]
  change (x.out ++ y.out).data[i]? = _
  rw [ByteArray.data_append, Array.getElem?_append]
  rfl

private theorem varies_joined (P Q : Blob → Prop) (n i : Nat)
    (hp : ∃ x, P x) (hq : ∃ y, Q y) (hl : ∀ {x}, P x → length x = n) :
    varies (Joined P Q) i ↔ if i < n then varies P i else varies Q (i - n) := by
  constructor
  · rintro ⟨_, _, ⟨x, y, hx, hy, rfl⟩, ⟨x', y', hx', hy', rfl⟩, ne⟩
    rw [lookup, lookup, hl hx, hl hx'] at ne
    split <;> rename_i h <;> simp only [h, ↓reduceIte] at ne
    · exact ⟨x, x', hx, hx', ne⟩
    · exact ⟨y, y', hy, hy', ne⟩
  · split
    · rintro ⟨x, x', hx, hx', ne⟩
      obtain ⟨y, hy⟩ := hq
      refine ⟨_, _, ⟨x, y, hx, hy, rfl⟩, ⟨x', y, hx', hy, rfl⟩, ?_⟩
      simpa only [lookup, hl hx, hl hx', ite_eq_left ‹i < n›] using ne
    · rintro ⟨y, y', hy, hy', ne⟩
      obtain ⟨x, hx⟩ := hp
      refine ⟨_, _, ⟨x, y, hx, hy, rfl⟩, ⟨x, y', hx, hy', rfl⟩, ?_⟩
      simpa only [lookup, hl hx, ite_eq_right ‹¬ i < n›] using ne

universe u v
variable {S : Type u} {T : Type v} [Blob.Image S] [Blob.Image T] [Sized S] [Sized T]

private theorem prepend_same [ConstantPadding S] (a b : S) (P Q : Blob → Prop)
    (hp : ∃ x, P x) (hq : ∃ y, Q y) (m i : Nat) (hi : i < width S + m)
    (h : ∀ j, j < m → (varies P j ↔ varies Q j)) :
    varies (Joined (Blob.IsImage a) P) i ↔ varies (Joined (Blob.IsImage b) Q) i := by
  rw [varies_joined _ _ (width S) _ (Sized.inhabitedImage a).exists_image hp Sized.size_eq,
      varies_joined _ _ (width S) _ (Sized.inhabitedImage b).exists_image hq Sized.size_eq]
  split
  · exact ConstantPadding.same a b ⟨i, by assumption⟩
  · exact h _ (by omega)

theorem pairPadding [ConstantPadding S] [ConstantPadding T] : ConstantPadding (S × T) :=
  ⟨fun a b i => prepend_same a.1 b.1 _ _
    (Sized.inhabitedImage a.2).exists_image (Sized.inhabitedImage b.2).exists_image
    (width T) i.val i.isLt (fun j hj => ConstantPadding.same a.2 b.2 ⟨j, hj⟩)⟩

private theorem listPadding [ConstantPadding S] (xs ys : List S) (he : xs.length = ys.length)
    (i : Nat) (hi : i < xs.length * width S) :
    varies (sequenceImage xs) i ↔ varies (sequenceImage ys) i := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm] at hi
      exact prepend_same x y _ _ (listLen xs).inhabited.exists_image
        (listLen ys).inhabited.exists_image _ i hi (ih ys (Nat.succ.inj he))

theorem vectorPadding [ConstantPadding S] (n : Nat) : ConstantPadding (Vector S n) :=
  ⟨fun xs ys i => listPadding xs.toList ys.toList (by simp) i.val
    (by rw [Vector.length_toList]; exact i.isLt)⟩

end Silmaril.Proofs.Blob.Bytemuck
