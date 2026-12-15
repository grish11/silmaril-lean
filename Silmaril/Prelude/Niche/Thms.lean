module

public import Silmaril.Prelude.Niche.Defs
import Silmaril.Proofs.Prelude.Niche.Checked

/-! # Fixed-width exclusions and exact checked decoders -/

@[expose] public section
namespace Silmaril

universe u
variable {T : Type u}

instance [Zero T] [b : IntegerBounds T] : Nonempty (NonZero T) := by
  by_cases h : b.lower = 0
  · exact ⟨⟨b.upper, fun e => b.distinct (h.trans e.symm)⟩⟩
  · exact ⟨⟨b.lower, h⟩⟩

instance [b : IntegerBounds T] : Nonempty (Interior T) :=
  b.between.elim fun x h => ⟨⟨x, h⟩⟩

section Fixed
variable [Blob.Image T] [Blob.Bytes T] [Blob.Sized T]

theorem isNiche_iff (b : ByteArray) :
    IsNiche T b ↔ b.size = Blob.width T ∧ ∀ x : T, Blob.bytes x ≠ b :=
  Proofs.Prelude.Niche.isNiche_iff b

/-- An exact decoder decides the entire excluded set when guarded by the width check. -/
theorem isNiche_iff_none [Blob.Decoder (ByteStruct.codec T)] (b : ByteArray)
    (exactDecode : ∀ x : T, ByteStruct.decode? T b = some x ↔ Blob.bytes x = b) :
    IsNiche T b ↔ b.size = Blob.width T ∧ ByteStruct.decode? T b = none := by
  simp only [isNiche_iff, Option.eq_none_iff_forall_ne_some, ne_eq, exactDecode]

namespace Restricted
variable {p : T → Prop}

theorem isNiche_bytes_iff [Blob.Decoder (ByteStruct.codec T)] (v : T) :
    IsNiche (Restricted T p) (Blob.bytes v) ↔ ¬p v :=
  Proofs.Prelude.Niche.restricted v

@[instance_reducible] def niche [Blob.Decoder (ByteStruct.codec T)] [Nonempty (Restricted T p)] (v : T) (h : ¬p v) :
    HasNiche (Restricted T p) :=
  ⟨inferInstance, Blob.bytes v, (isNiche_bytes_iff v).2 h⟩

omit [Blob.Sized T] in
theorem decode_value [DecidablePred p] [Blob.Decoder (ByteStruct.codec T)]
    (b : ByteArray) (x : Restricted T p) :
    ByteStruct.decode? (Restricted T p) b = some x ↔ ByteStruct.decode? T b = some x.value :=
  Proofs.Prelude.Niche.decode_restricted b x

theorem decode_eq_some [DecidablePred p] [ByteStruct.IntegerLE T]
    (b : ByteArray) (x : Restricted T p) :
    ByteStruct.decode? (Restricted T p) b = some x ↔ Blob.bytes x = b :=
  (decode_value b x).trans (ByteStruct.IntegerLE.decode_eq_some b x.value)

end Restricted

variable [Blob.Decoder (ByteStruct.codec T)]

instance [Zero T] [Nonempty (NonZero T)] : HasNiche (NonZero T) :=
  Restricted.niche 0 (fun h => h rfl)

instance [Null T] [Nonempty (NonNull T)] : HasNiche (NonNull T) :=
  Restricted.niche Null.null (fun h => h rfl)

instance [b : IntegerBounds T] : HasNiche (Interior T) :=
  Restricted.niche b.lower (fun h => h.1 rfl)

theorem NonZero.isNiche_iff [Zero T] (x : T) :
    IsNiche (NonZero T) (Blob.bytes x) ↔ x = 0 := by
  rw [Restricted.isNiche_bytes_iff]
  simp

theorem NonNull.isNiche_iff [Null T] (x : T) :
    IsNiche (NonNull T) (Blob.bytes x) ↔ x = Null.null := by
  rw [Restricted.isNiche_bytes_iff]
  simp

theorem Interior.isNiche_iff [b : IntegerBounds T] (x : T) :
    IsNiche (Interior T) (Blob.bytes x) ↔ x = b.lower ∨ x = b.upper := by
  rw [Restricted.isNiche_bytes_iff]
  by_cases h : x = b.lower <;> simp [h]

end Fixed

namespace ScalarChar

theorem decode_eq_some (b : ByteArray) (c : Char) :
    ByteStruct.decode? Char b = some c ↔ Blob.bytes c = b :=
  Proofs.Prelude.Niche.decode_char b c

theorem decode_word (u : UInt32) : ByteStruct.decode? Char (Blob.bytes u) = ofWord? u := by
  change (ByteStruct.decode? UInt32 (Blob.bytes u)).bind ofWord? = _
  simp

theorem invalid_iff (u : UInt32) :
    ¬u.isValidChar ↔ (0xD800 ≤ u.toNat ∧ u.toNat ≤ 0xDFFF) ∨ 0x110000 ≤ u.toNat := by
  unfold UInt32.isValidChar Nat.isValidChar
  omega

theorem isNiche_word_iff (u : UInt32) :
    IsNiche Char (Blob.bytes u) ↔ (0xD800 ≤ u.toNat ∧ u.toNat ≤ 0xDFFF) ∨ 0x110000 ≤ u.toNat := by
  rw [isNiche_iff_none _ (decode_eq_some _), decode_word, ← invalid_iff]
  change (4 = 4 ∧ ofWord? u = none) ↔ _
  simp [ofWord?]

instance : HasNiche Char :=
  ⟨⟨'a'⟩, Blob.bytes (0xD800 : UInt32), (isNiche_word_iff _).2 (by decide)⟩

end ScalarChar
end Silmaril
