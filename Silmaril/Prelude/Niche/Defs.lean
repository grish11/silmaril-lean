module

public import Silmaril.Prelude.ByteStruct.Codec.Thms
public import Silmaril.Prelude.Niche.Types
public import Silmaril.Prelude.Unicode.Defs

/-! # Excluded fixed-width byte patterns and checked scalar restrictions -/

@[expose] public section

namespace Silmaril

universe u v
variable {T : Type u}

/-- The entire set of holes in a fixed-width image. Wrong lengths never qualify. -/
def IsNiche (T : Type u) [Blob.Image T] [Blob.Sized T] (b : ByteArray) : Prop :=
  b.size = Blob.width T ∧ ∀ x : T, ¬Blob.IsImage x (Blob.ofBytes b)

/-- A specific hole, with a live value ruling out vacuous exclusion. -/
class HasNiche (T : Type u) [Blob.Image T] [Blob.Sized T] where
  inhabited : Nonempty T
  sentinel : ByteArray
  excluded : IsNiche T sentinel

namespace Restricted

variable {accept : T → Prop}

instance {A : Type v} {abi : A} [a : ByteStruct.Alignment abi T] :
    ByteStruct.Alignment abi (Restricted T accept) := ⟨a.align, a.positive⟩

variable [Blob.Image T] [Blob.Bytes T]

instance : Blob.Image (Restricted T accept) := Blob.imageOfBytes (Blob.bytes ∘ value)
instance : Blob.Bytes (Restricted T accept) := Blob.Bytes.ofFn (Blob.bytes ∘ value)
instance [Blob.Sized T] : Blob.Sized (Restricted T accept) :=
  Blob.Sized.ofBytes (Blob.width T) fun x => Blob.bytes_size x.value

instance [DecidablePred accept] [Blob.Decoder (ByteStruct.codec T)] :
    Blob.Decoder (ByteStruct.codec (Restricted T accept)) where
  decode? b := (ByteStruct.decode? T b).bind of?
  roundtrip x := by
    change (ByteStruct.decode? T (Blob.bytes x.value)).bind of? = _
    simp [of?, x.allowed]

end Restricted

instance : IntegerBounds UInt128 := ⟨0, UInt128.ofNat (2 ^ 128 - 1), by decide, ⟨1, by decide⟩⟩
instance : IntegerBounds Int128 := ⟨Int128.ofInt (-(2 ^ 127)), Int128.ofInt (2 ^ 127 - 1), by decide, ⟨1, by decide⟩⟩

instance (t : ScalarABI.Target) : ByteStruct.Alignment t Char := .ofRust t Char .char rfl

namespace ScalarChar

/-- Reject surrogates and out-of-range words before constructing a character. -/
def ofWord? (u : UInt32) : Option Char :=
  if h : u.isValidChar then some ⟨u, h⟩ else none

instance : Blob.Decoder (ByteStruct.codec Char) where
  decode? b := (ByteStruct.decode? UInt32 b).bind ofWord?
  roundtrip c := by
    change (ByteStruct.decode? UInt32 (Blob.bytes c.val)).bind ofWord? = _
    simp [ofWord?, c.valid]

end ScalarChar
end Silmaril
