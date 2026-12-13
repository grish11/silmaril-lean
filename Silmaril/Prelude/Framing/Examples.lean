module

import Silmaril.Prelude.Framing.Thms
import Init.Data.ByteArray.Lemmas

/-! Kernel-checked examples of exact framing and its limits. -/

namespace Silmaril.Blob

-- Inverse validity also works for values other than bytes.
example {S : Type} [Silmaril.Image Nat S] (x : S) (h : Silmaril.IsImage x 3) : Valid S 3 :=
  Valid.of_image h

private def a : ByteArray := ⟨#[0]⟩
private def b : ByteArray := ⟨#[1]⟩

section Fixed

-- Two states share the only supported byte.
local instance : Image Bool := imageOfBytes fun _ => a

private theorem width {x : Bool} {p : ByteArray} (h : IsImage x (ofBytes p)) : p.size = 1 := by
  rw [Erased.mk_inj.mp h]
  rfl

local instance : PrefixFree Bool := .of_width width

private theorem one : UniquePrefix Bool a 1 :=
  (ValidPrefix.full (Valid.of_image (show IsImage true (ofBytes a) from rfl))).unique

example (tail : ByteArray) : UniquePrefix Bool (a ++ tail) 1 := one.append tail

example (x : Bool) : Framed .unique [x] a := by
  simpa using (Framed.cons_unique (xs := []) (r := ByteArray.empty) rfl
    (show IsImage x (ofBytes a) from rfl) (by decide))

example : ¬ ∃ n, ValidPrefix Bool ByteArray.empty n := by
  rintro ⟨n, h⟩
  have := h.eq_width width
  have := h.1
  simp at this
  omega

example : ¬ ValidPrefix Bool a 2 := fun h => (by decide : ¬ 2 ≤ a.size) h.1

end Fixed

-- The tag gives the number of following payload bytes. Empty packets are excluded.
private def announced (p : ByteArray) : Nat :=
  ((p.extract 0 1).data[0]?.getD 0).toNat + 1

private structure Packet where
  data : ByteArray
  size_eq : data.size = announced data

local instance : Image Packet := imageOfBytes Packet.data

private theorem packet_length {p : ByteArray} {n : Nat} (h : ValidPrefix Packet p n) :
    n = announced p := by
  obtain ⟨x, hx⟩ := h.2.exists_state
  have e := x.size_eq
  rw [← Erased.mk_inj.mp hx] at e
  have len : (p.extract 0 n).size = n := by simp [h.1]
  rw [len] at e
  have pos : 1 ≤ n := by unfold announced at e; omega
  simpa [announced, ByteArray.extract_extract, pos] using e

local instance : PrefixFree Packet := ⟨fun h k => (packet_length h).trans (packet_length k).symm⟩

private def small : Packet := ⟨a, by decide⟩
private def big : Packet := ⟨b ++ a, by decide⟩

example : small.data.size ≠ big.data.size := by decide

example : @IsImage (List Packet) (uniqueListImage Packet) [small, big] (ofBytes (a ++ (b ++ a))) := by
  rw [uniqueListImage_iff]
  apply Framed.cons_unique _ rfl (by decide)
  simpa using (Framed.cons_unique (xs := []) (r := ByteArray.empty) rfl
    (show IsImage big (ofBytes (b ++ a)) from rfl) (by decide))

-- A truncated packet has no valid prefix.
example : ¬ ∃ n, ValidPrefix Packet b n := by
  rintro ⟨n, h⟩
  exact (by decide : ¬ announced b ≤ b.size) (packet_length h ▸ h.1)

-- Every byte string represents itself, including the empty one. Shortest cannot
-- skip a zero-width choice even when longer valid prefixes exist.
private theorem zero (p : ByteArray) : MinPrefix ByteArray p 0 :=
  ⟨⟨Nat.zero_le _, ⟨p.extract 0 0, rfl⟩⟩, fun _ => Nat.zero_le _⟩

example (p x : ByteArray) (xs : List ByteArray) : ¬ Framed .shortest (x :: xs) p := by
  rintro ⟨n, hn, pos, _⟩
  have := hn.least (zero p).valid
  omega

example (policy : Policy) : Framed policy ([] : List ByteArray) ByteArray.empty := rfl
example (policy : Policy) : ¬ Framed policy [ByteArray.empty] ByteArray.empty := by simp

-- The language {a, aa, ab}. Both aa and a|a consume exactly the same bytes.
private inductive Word where
  | single | double | mixed

private def Word.bytes : Word → ByteArray
  | .single => a
  | .double => a ++ a
  | .mixed => a ++ b

local instance : Image Word := imageOfBytes Word.bytes

private theorem bounds {p : ByteArray} {n : Nat} (h : ValidPrefix Word p n) :
    1 ≤ n ∧ n ≤ 2 := by
  obtain ⟨x, hx⟩ := h.2.exists_state
  have len : n = x.bytes.size := by simpa [h.1] using congrArg ByteArray.size (Erased.mk_inj.mp hx)
  rw [len]
  cases x <;> decide

private theorem first : MinPrefix Word a 1 :=
  ⟨ValidPrefix.full (Valid.of_image (show IsImage Word.single (ofBytes a) from rfl)),
    fun k => (bounds k).1⟩

private theorem two (tail : ByteArray) : MaxPrefix Word ((a ++ a) ++ tail) 2 :=
  ⟨(ValidPrefix.full (Valid.of_image (show IsImage Word.double (ofBytes (a ++ a)) from rfl))).append tail,
    fun k => (bounds k).2⟩

example : IsImage (Shortest.mk [Word.single, .single]) (ofBytes (a ++ a)) := by
  rw [shortest_image_iff]
  exact ⟨1, first.append a, by decide, rfl, 1, first, by decide, rfl, rfl⟩

example : IsImage (Longest.mk [Word.double]) (ofBytes (a ++ a)) := by
  rw [longest_image_iff]
  exact ⟨2, two ByteArray.empty, by decide, rfl, rfl⟩

example : ¬ ∃ n, UniquePrefix Word (a ++ a) n := by
  rintro ⟨n, h⟩
  have := h.only (first.append a).valid
  have := h.only (two ByteArray.empty).valid
  omega

-- The ordinary concatenation a|ab exists. Longest selects aa and leaves b,
-- which has no valid prefix. It cannot backtrack to a or discard b.
private theorem invalid : ¬ ∃ n, ValidPrefix Word b n := by
  rintro ⟨n, h⟩
  have := (bounds h).1
  have : n ≤ 1 := h.1
  have : n = 1 := by omega
  subst n
  obtain ⟨x, hx⟩ := h.2.exists_state
  have bad : b = x.bytes := Erased.mk_inj.mp hx
  have ne : b ≠ x.bytes := by cases x <;> decide
  exact ne bad

example : Word.single.bytes ++ Word.mixed.bytes = (a ++ a) ++ b := by decide

example (xs : List Word) : ¬ Framed .longest xs ((a ++ a) ++ b) := by
  intro frames
  cases xs with
  | nil => exact (by decide : (a ++ a) ++ b ≠ ByteArray.empty) frames
  | cons x xs =>
    obtain ⟨n, hn, _, _, rest⟩ := frames
    have : n = 2 := hn.eq_length (two b)
    subst n
    change Framed .longest xs b at rest
    cases xs with
    | nil => exact (by decide : b ≠ ByteArray.empty) rest
    | cons _ _ => obtain ⟨m, hm, _⟩ := rest; exact invalid ⟨m, hm.valid⟩

-- Checking the first split alone would accept aa|a|a. Longest demands aa|aa.
example : ¬ Framed .longest [Word.double, .single, .single] ((a ++ a) ++ (a ++ a)) := by
  rintro ⟨n, hn, _, _, m, hm, _, hx, _⟩
  have : n = 2 := hn.eq_length (two (a ++ a))
  subst n
  have : m = 2 := hm.eq_length (two ByteArray.empty)
  subst m
  exact (by decide : a ++ a ≠ a) (Erased.mk_inj.mp hx)

end Silmaril.Blob
