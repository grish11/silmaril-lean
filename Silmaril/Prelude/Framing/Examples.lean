module

import Silmaril.Prelude.Framing.Thms
import Silmaril.Prelude.Blob.Facts.Thms
import Init.Data.ByteArray.Lemmas
meta import Silmaril.Prelude.Framing.Thms

/-! Kernel-checked examples of exact framing and its limits. -/

namespace Silmaril.Blob

-- Inverse validity also works for values other than bytes.
example {S : Type} [Silmaril.Image Nat S] (x : S) (h : Silmaril.IsImage x 3) : Valid S 3 :=
  Valid.of_image h

-- Only a canonical abstract observation is available. No Bytes instance is used.
example {T : Type 1} [Image T] [BlobLike T] (t : T) (n : Nat)
    [UniquePrefix UInt16 t n] : ValidPrefix UInt16 t n := inferInstance

example {S : Type} [Image S] (b : Blob) (h : ∃ n, ValidPrefix S b n) :
    (∃ n, MinPrefix S b n) ∧ (∃ n, MaxPrefix S b n) :=
  ⟨exists_minPrefix_iff.2 h, exists_maxPrefix_iff.2 h⟩

example {S : Type} [Image S] [UniquePrefixes S] (b : Blob) :
    (∃ n, UniquePrefix S b n) ↔ ∃ n, ValidPrefix S b n := exists_uniquePrefix_iff

private def a : ByteArray := ⟨#[0]⟩
private def b : ByteArray := ⟨#[1]⟩

-- Use the existing list dictionary. Successful framing implies catenation.
example (xs : List UInt16) : Framed .unique xs (sequenceBytes xs) :=
  (framed_iff_list_image (by decide)).2 (listSpec xs).mem

-- Only the left side opts in. The right side uses the packed list instance.
example {S : Type} [Image S] [Sized S] (pos : 0 < width S) (xs : List S) (p : ByteArray) :
    (letI := uniqueListImage S; IsImage xs (ofBytes p)) ↔ IsImage xs (ofBytes p) :=
  uniqueListImage_iff.trans (framed_iff_list_image pos)

example (xs : List UInt16) :
    (letI := uniqueListImage UInt16
     letI := uniqueListBytes UInt16 (fun _ => Nat.zero_lt_succ 1)
     bytes xs) = bytes xs := rfl

-- The size provider needs neither executable bytes nor a singleton image.
example {S : Type} [Image S] [PrefixFree S] [DynSized S] (pos : ∀ x : S, 0 < byteLength x)
    (xs : List S) :
    letI := uniqueListImage S
    letI := uniqueListDynSized S pos
    HasImage xs ∧ byteLength xs = (xs.map byteLength).sum :=
  ⟨(uniqueListLen pos xs).inhabited, rfl⟩

example {S : Type} [Image S] [BlobLike S] {xs : List S} {p : ByteArray} {policy : Policy}
    (h : Framed policy xs p) : Catenates xs p :=
  (catenates_iff xs p).2 (sequenceImage_iff_concat.1 h.sequenceImage)

section Fixed

-- Two states share the only supported byte.
local instance : Image Bool := imageOfBytes fun _ => a
local instance : Bytes Bool := Bytes.ofFn fun _ => a
local instance : Sized Bool := Sized.ofBytes 1 (fun _ => rfl)

private theorem one : UniquePrefix Bool a 1 :=
  (ValidPrefix.full (Valid.of_image (show IsImage true (ofBytes a) from rfl))).unique

example : UniquePrefix Bool (ofBytes a) 1 := one.transfer rfl

example (tail : ByteArray) : UniquePrefix Bool (a ++ tail) 1 := one.append tail

example (x : Bool) : Framed .unique [x] a := by
  simpa using (Framed.cons_unique (xs := []) (r := ByteArray.empty) rfl
    (show IsImage x (ofBytes a) from rfl) (by decide))

example : ¬ ∃ n, ValidPrefix Bool ByteArray.empty n := by
  rintro ⟨n, h⟩
  have : n = 1 := h.eq_width
  have := h.bound
  simp at this
  omega

-- Sufficient space and a supported width do not imply a supported byte pattern.
example : ¬ ∃ n, ValidPrefix Bool b n := by
  rintro ⟨n, h⟩
  have : n = 1 := h.eq_width
  subst n
  obtain ⟨_, bad⟩ := h.image.exists_state
  exact (by decide : b ≠ a) (Blob.ofBytes_inj.mp bad)

example : ¬ ValidPrefix Bool a 2 := fun h => (by decide : ¬ 2 ≤ a.size) h.bound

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
  obtain ⟨x, hx⟩ := h.image.exists_state
  have e := x.size_eq
  rw [← Blob.ofBytes_inj.mp hx] at e
  have len : (p.extract 0 n).size = n := by simp [h.bound]
  rw [len] at e
  have pos : 1 ≤ n := by unfold announced at e; omega
  simpa [announced, ByteArray.extract_extract, pos] using e

local instance : PrefixFree Packet := ⟨fun h k => (packet_length h).trans (packet_length k).symm⟩

example : UniquePrefixes Packet := inferInstance

private def small : Packet := ⟨a, by decide⟩
private def big : Packet := ⟨b ++ a, by decide⟩

example : small.data.size ≠ big.data.size := by decide

-- Local instance search on a plain list of variable-width packets.
example :
    letI := uniqueListImage Packet
    IsImage [small, big] (ofBytes (a ++ (b ++ a))) := by
  rw [uniqueListImage_iff]
  apply Framed.cons_unique _ rfl (by decide)
  simpa using (Framed.cons_unique (xs := []) (r := ByteArray.empty) rfl
    (show IsImage big (ofBytes (b ++ a)) from rfl) (by decide))

local instance : Bytes Packet := Bytes.ofFn Packet.data
local instance : DynSized Packet := DynSized.ofBytes

private theorem packet_pos (x : Packet) : 0 < (bytes x).size := by
  change 0 < x.data.size
  rw [x.size_eq]
  exact Nat.zero_lt_succ _

example (xs : List Packet) :
    letI := uniqueListImage Packet
    letI := uniqueListBytes Packet packet_pos
    letI := uniqueListDynSized Packet packet_pos
    Valid (List Packet) (ofBytes (bytes xs)) ∧ (bytes xs).size = byteLength xs := by
  letI := uniqueListImage Packet
  letI := uniqueListBytes Packet packet_pos
  letI := uniqueListDynSized Packet packet_pos
  exact ⟨Valid.of_image (Bytes.spec xs).mem, bytes_size xs⟩

-- Exercise the executable dictionaries on both a mixed-width list and the empty list.
#guard
  letI := uniqueListImage Packet
  letI := uniqueListBytes Packet packet_pos
  letI := uniqueListDynSized Packet packet_pos
  let xs := [small, big]
  bytes xs == a ++ (b ++ a) && byteLength xs == 3 &&
    bytes ([] : List Packet) == ByteArray.empty && byteLength ([] : List Packet) == 0

-- A truncated packet has no valid prefix.
example : ¬ ∃ n, ValidPrefix Packet b n := by
  rintro ⟨n, h⟩
  exact (by decide : ¬ announced b ≤ b.size) (packet_length h ▸ h.bound)

-- Zero-width elements can occur in the plain packed image, but not in a frame.
example (x : Vector UInt8 0) :
    IsImage [x] (ofBytes ByteArray.empty) ∧ ¬ Framed .unique [x] ByteArray.empty := by
  have spec := (listSpec [x]).mem
  have len := (listLen [x]).length_eq spec
  have empty : sequenceBytes [x] = ByteArray.empty :=
    ByteArray.size_eq_zero_iff.1 (by simpa [show width (Vector UInt8 0) = 0 from rfl] using len)
  exact ⟨empty ▸ spec, by simp⟩

-- Every byte string represents itself, including the empty one. Shortest cannot
-- skip a zero-width choice even when longer valid prefixes exist.
private theorem emptyMin (p : ByteArray) : MinPrefix ByteArray p 0 :=
  { toValidPrefix := validPrefix_byteArray_iff.2 ⟨Nat.zero_le _, ⟨p.extract 0 0, rfl⟩⟩
    least := fun _ => Nat.zero_le _ }

example (p x : ByteArray) (xs : List ByteArray) : ¬ Framed .shortest (x :: xs) p := by
  rintro ⟨n, hn, pos, _⟩
  have := hn.least (emptyMin p).toValidPrefix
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
local instance : Bytes Word := Bytes.ofFn Word.bytes
local instance : DynSized Word := DynSized.ofBytes

private theorem bounds {p : ByteArray} {n : Nat} (h : ValidPrefix Word p n) :
    1 ≤ n ∧ n ≤ 2 := by
  obtain ⟨x, len⟩ := (sizeSupport_iff n).1 h.sizeSupport
  rw [← len]
  cases x <;> decide

private theorem first : MinPrefix Word a 1 :=
  { toValidPrefix := ValidPrefix.full (Valid.of_image (show IsImage Word.single (ofBytes a) from rfl))
    least := fun k => (bounds k).1 }

private theorem two (tail : ByteArray) : MaxPrefix Word ((a ++ a) ++ tail) 2 := by
  have img : IsImage Word.double (ofBytes (a ++ a)) := rfl
  exact { toValidPrefix := (ValidPrefix.full (Valid.of_image img)).append tail
          greatest := fun k => (bounds k).2 }

example : IsImage (Shortest.mk [Word.single, .single]) (ofBytes (a ++ a)) := by
  rw [shortest_image_iff]
  exact ⟨1, first.append a, by decide, rfl, 1, first, by decide, rfl, rfl⟩

example : IsImage (Longest.mk [Word.double]) (ofBytes (a ++ a)) := by
  rw [longest_image_iff]
  exact ⟨2, two ByteArray.empty, by decide, rfl, rfl⟩

-- The boundary of a is unique in isolation. Extension adds a longer candidate.
example : UniquePrefix Word a 1 :=
  uniquePrefix_iff.2 ⟨first, { toValidPrefix := first.toValidPrefix, greatest := fun k => k.bound }⟩

example : ¬ ∃ n, UniquePrefix Word (a ++ a) n := by
  rintro ⟨n, h⟩
  have := h.only (first.append a).toValidPrefix
  have := h.only (two ByteArray.empty).toValidPrefix
  omega

-- The ordinary concatenation a|ab exists. Longest selects aa and leaves b,
-- which has no valid prefix. It cannot backtrack to a or discard b.
private theorem invalid : ¬ ∃ n, ValidPrefix Word b n := by
  rintro ⟨n, h⟩
  have := (bounds h).1
  have : n ≤ 1 := h.bound
  have : n = 1 := by omega
  subst n
  obtain ⟨x, hx⟩ := h.image.exists_state
  have bad : b = x.bytes := Blob.ofBytes_inj.mp hx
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
  exact (by decide : a ++ a ≠ a) (Blob.ofBytes_inj.mp hx)

end Silmaril.Blob
