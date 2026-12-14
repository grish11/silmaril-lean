module

public import Silmaril.Prelude.Blob.Contents.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
public import Silmaril.Prelude.ByteVec.Thms

/-! # Byte-aligned little-endian values -/

@[expose] public section
namespace Silmaril.Blob

variable {n : Nat}

/-- Infer the width without silently truncating a partial high byte.
Instance search cannot factor a numeral such as 4096 into `8 * n`. -/
class ByteWidth (bits : Nat) (count : outParam Nat) : Prop where
  eq : bits = 8 * count

instance : ByteWidth (8 * n) n := ⟨rfl⟩
instance : ByteWidth (n * 8) n := ⟨Nat.mul_comm _ _⟩
instance : ByteWidth 0 0 := ⟨rfl⟩
instance : ByteWidth 8 1 := ⟨rfl⟩
instance : ByteWidth 16 2 := ⟨rfl⟩
instance : ByteWidth 32 4 := ⟨rfl⟩
instance : ByteWidth 64 8 := ⟨rfl⟩
instance : ByteWidth 128 16 := ⟨rfl⟩
instance : ByteWidth 256 32 := ⟨rfl⟩
instance : ByteWidth 512 64 := ⟨rfl⟩
instance : ByteWidth 1024 128 := ⟨rfl⟩
instance : ByteWidth 2048 256 := ⟨rfl⟩
instance : ByteWidth 4096 512 := ⟨rfl⟩
instance : ByteWidth 8192 1024 := ⟨rfl⟩
instance : ByteWidth 16384 2048 := ⟨rfl⟩
instance : ByteWidth 32768 4096 := ⟨rfl⟩

section
variable {bits : Nat}

instance [ByteWidth bits n] : Image (PackedNat bits) := imageOfBytes (buffer ∘ PackedNat.toListLE)
instance [ByteWidth bits n] : Bytes (PackedNat bits) := Bytes.ofFn (buffer ∘ PackedNat.toListLE)
instance [ByteWidth bits n] : Sized (PackedNat bits) := Sized.ofBytes n fun v => by
  change v.toListLE.length = n
  rw [PackedNat.length_toListLE, ByteWidth.eq (bits := bits)]
  omega
end

instance : Image (ByteVec n) := imageOfBytes ByteVec.toByteArray
instance : Bytes (ByteVec n) := Bytes.ofFn ByteVec.toByteArray
instance : Sized (ByteVec n) := Sized.ofBytes n ByteVec.toByteArray_size

instance : Image PackedBytes := imageOfBytes (buffer ∘ PackedBytes.toListLE)
instance : Bytes PackedBytes := Bytes.ofFn (buffer ∘ PackedBytes.toListLE)
instance : DynSized PackedBytes :=
  DynSized.withLength PackedBytes.byteLength PackedBytes.toListLE_length

end Silmaril.Blob
