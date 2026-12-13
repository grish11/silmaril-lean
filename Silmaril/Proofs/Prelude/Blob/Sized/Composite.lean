module

public import Silmaril.Prelude.Blob.Sized.Defs

public section
namespace Silmaril.Proofs.Blob.Sized
open Silmaril.Blob
universe u v
variable {S : Type u} {T : Type v} [Blob.Image S] [Blob.Image T] [Sized S] [Sized T]

private theorem joinLen {P Q : Blob → Prop} {n m : Nat}
    (p : ∃ x, P x) (q : ∃ y, Q y)
    (hp : ∀ {x}, P x → length x = n) (hq : ∀ {y}, Q y → length y = m) :
    (∃ b, Joined P Q b) ∧ (∀ {b}, Joined P Q b → length b = n + m) := by
  obtain ⟨x, hx⟩ := p
  obtain ⟨y, hy⟩ := q
  refine ⟨⟨_, x, y, hx, hy, rfl⟩, ?_⟩
  rintro _ ⟨_, _, ha, hb, rfl⟩
  rw [length_append, hp ha, hq hb]

theorem pairLen (t : S × T) : HasLen t (width S + width T) := by
  obtain ⟨he, hl⟩ := joinLen (Sized.inhabitedImage t.1).exists_image
    (Sized.inhabitedImage t.2).exists_image Sized.size_eq Sized.size_eq
  exact ⟨⟨he⟩, hl⟩

theorem listLen (xs : List S) : HasLen xs (xs.length * width S) := by
  induction xs with
  | nil =>
    refine ⟨⟨⟨_, rfl⟩⟩, ?_⟩
    rintro _ rfl
    simp
  | cons x xs ih =>
    obtain ⟨he, hl⟩ := joinLen (Sized.inhabitedImage x).exists_image
      ih.inhabited.exists_image Sized.size_eq ih.length_eq
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ⟨⟨he⟩, hl⟩

private theorem joinCanon {A : Type u} {B : Type v} [Blob.Image A] [Blob.Image B]
    {a : A} {b : B} {x y : ByteArray}
    (ha : Blob.CanonImage a (ofBytes x)) (hb : Blob.CanonImage b (ofBytes y)) :
    Joined (Blob.IsImage a) (Blob.IsImage b) (ofBytes (x ++ y)) ∧
      ∀ {w}, Joined (Blob.IsImage a) (Blob.IsImage b) w → w = ofBytes (x ++ y) := by
  refine ⟨⟨_, _, ha.mem, hb.mem, (append_ofBytes x y).symm⟩, ?_⟩
  rintro _ ⟨_, _, hx, hy, rfl⟩
  rw [ha.only hx, hb.only hy, append_ofBytes]

theorem pairSpec [Bytes S] [Bytes T] (t : S × T) :
    Blob.CanonImage t (ofBytes (bytes t.1 ++ bytes t.2)) := by
  obtain ⟨he, hu⟩ := joinCanon (Bytes.spec t.1) (Bytes.spec t.2)
  exact ⟨he, hu⟩

theorem listSpec [Bytes S] (xs : List S) :
    Blob.CanonImage xs (ofBytes (sequenceBytes xs)) := by
  induction xs with
  | nil => exact ⟨rfl, id⟩
  | cons x xs ih =>
    obtain ⟨he, hu⟩ := joinCanon (Bytes.spec x) ih
    exact ⟨he, hu⟩

end Silmaril.Proofs.Blob.Sized
