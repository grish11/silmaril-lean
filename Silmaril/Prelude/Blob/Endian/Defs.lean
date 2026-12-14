module

public import Silmaril.Prelude.Blob.Sized.Thms
public import Silmaril.Prelude.Bytes.Digits.Defs

/-! # Explicit big-endian selection for a little-endian word -/

@[expose] public section
namespace Silmaril.Blob

/-- The default bytes encode an unsigned value, with the low byte first. -/
class UnsignedLE (W : Type) [Image W] [Bytes W] [Sized W] [LT W] where
  toNat : W → Nat
  decode : ∀ x, KBytes.leVal (bytes x).data.toList = toNat x
  lt_iff : ∀ x y : W, x < y ↔ toNat x < toNat y

/-- Change byte order for one word. Wrapping each list element preserves element order. -/
structure BE (W : Type) where
  value : W
  deriving DecidableEq, Repr, Inhabited

abbrev be {W : Type} (x : W) : BE W := ⟨x⟩

variable {W : Type} [Image W] [Bytes W] [Sized W] [LT W]

def BE.contents (w : BE W) : ByteArray := ⟨(bytes w.value).data.reverse⟩

instance [UnsignedLE W] : Image (BE W) := imageOfBytes BE.contents
instance [UnsignedLE W] : Bytes (BE W) := Bytes.ofFn BE.contents
instance [UnsignedLE W] : Sized (BE W) := Sized.ofBytes (width W) fun w => by
  change (bytes w.value).data.reverse.size = _
  rw [Array.size_reverse]
  exact bytes_size w.value

end Silmaril.Blob
