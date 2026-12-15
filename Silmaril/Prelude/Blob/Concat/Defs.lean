module

public import Silmaril.Prelude.Blob.Algebra.Thms
public import Silmaril.Prelude.Blob.Contents.Thms

/-! # Byte concatenation for ropes and standard collections -/

@[expose] public section
namespace Silmaril

instance : Mul KBytes := ⟨KBytes.append⟩
instance : One KBytes := ⟨KBytes.empty⟩
instance : EmptyCollection KBytes := ⟨KBytes.empty⟩

namespace Blob

/-- Abstract chunks need no executable byte projection. -/
instance : Image (List Blob) := ⟨fun xs b => b = concat xs⟩
noncomputable instance : BlobLike (List Blob) := { toCanon := Silmaril.Canon.ofFn concat }

instance : Image (List ByteArray) := imageOfBytes concatBytes
instance : Bytes (List ByteArray) := Bytes.ofFn concatBytes

universe u
variable {S : Type u}

/-- Opt into multiplication by concatenation without adding arithmetic instances
to the underlying type. The original image and byte provider are unchanged. -/
structure ByAppend (S : Type u) where
  value : S
  deriving Repr, DecidableEq

namespace ByAppend

instance [Append S] : Append (ByAppend S) := ⟨fun a b => ⟨a.value ++ b.value⟩⟩
instance [Append S] : Mul (ByAppend S) := ⟨(· ++ ·)⟩
instance [EmptyCollection S] : EmptyCollection (ByAppend S) := ⟨⟨∅⟩⟩
instance [EmptyCollection S] : One (ByAppend S) := ⟨∅⟩

instance [Image S] : Image (ByAppend S) := ⟨fun s => IsImage s.value⟩
instance [Image S] [Bytes S] : Bytes (ByAppend S) where
  bytes s := bytes s.value
  spec s := ⟨(Bytes.spec s.value).mem, (Bytes.spec s.value).only⟩

/-- There is no byte provider for an abstract blob. -/
noncomputable instance : BlobLike (ByAppend (List Blob)) :=
  { toCanon := Silmaril.Canon.ofFn (concat ∘ value) }

instance [Image S] [DynSized S] : DynSized (ByAppend S) where
  byteLength s := byteLength s.value
  inhabitedImage s := ⟨(DynSized.inhabitedImage s.value).exists_image⟩
  size_eq {s} := DynSized.size_eq (s := s.value)

end ByAppend
end Blob
end Silmaril
