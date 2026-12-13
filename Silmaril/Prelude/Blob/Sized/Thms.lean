module

public import Silmaril.Prelude.Blob.Sized.Defs
import Silmaril.Proofs.Prelude.Blob.Sized.Composite

@[expose] public section
namespace Silmaril.Blob

universe u v
variable {S : Type u} {T : Type v} [Image S] [Image T]

instance [DynSized S] (s : S) : HasLen s (byteLength s) :=
  ⟨DynSized.inhabitedImage s, DynSized.size_eq⟩

theorem bytes_size [DynSized S] [Bytes S] (s : S) : (bytes s).size = byteLength s :=
  (length_ofBytes _).symm.trans (DynSized.size_eq (Bytes.spec s).mem)

theorem support_byteLength [DynSized S] (s : S) : SizeSupport S (byteLength s) := by
  obtain ⟨b, h⟩ := (DynSized.inhabitedImage s).exists_image
  exact ⟨s, b, h, DynSized.size_eq h⟩

theorem sizeSupport_iff [DynSized S] (n : Nat) :
    SizeSupport S n ↔ ∃ s : S, byteLength s = n :=
  ⟨fun ⟨s, _, h, e⟩ => ⟨s, (DynSized.size_eq h).symm.trans e⟩,
   fun ⟨s, e⟩ => e ▸ support_byteLength s⟩

theorem sizeBound_iff [DynSized S] (n : Nat) :
    SizeBound S n ↔ ∀ s : S, byteLength s < n :=
  ⟨fun h s => h _ (support_byteLength s),
   fun h _ ⟨s, _, hb, e⟩ => e ▸ (DynSized.size_eq hb).symm ▸ h s⟩

variable [Sized S] [Sized T]

theorem fixed_support (n : Nat) : SizeSupport S n ↔ Nonempty S ∧ width S = n := by
  rw [sizeSupport_iff]
  exact ⟨fun ⟨s, h⟩ => ⟨⟨s⟩, h⟩, fun ⟨⟨s⟩, h⟩ => ⟨s, h⟩⟩

theorem pairLen (t : S × T) : HasLen t (width S + width T) :=
  Proofs.Blob.Sized.pairLen t

theorem listLen (xs : List S) : HasLen xs (xs.length * width S) :=
  Proofs.Blob.Sized.listLen xs

theorem pairSpec [Bytes S] [Bytes T] (t : S × T) :
    Blob.CanonImage t (ofBytes (bytes t.1 ++ bytes t.2)) :=
  Proofs.Blob.Sized.pairSpec t

theorem listSpec [Bytes S] (xs : List S) :
    Blob.CanonImage xs (ofBytes (sequenceBytes xs)) :=
  Proofs.Blob.Sized.listSpec xs

instance : Sized (S × T) where
  width := width S + width T
  inhabitedImage t := (pairLen t).inhabited
  size_eq := (pairLen _).length_eq

instance [Bytes S] [Bytes T] : Bytes (S × T) :=
  ⟨fun t => bytes t.1 ++ bytes t.2, pairSpec⟩

instance : DynSized (List S) where
  byteLength xs := xs.length * width S
  inhabitedImage xs := (listLen xs).inhabited
  size_eq := (listLen _).length_eq

instance [Bytes S] : Bytes (List S) :=
  ⟨sequenceBytes, listSpec⟩

instance {n : Nat} : Sized (Vector S n) where
  width := n * width S
  inhabitedImage xs := ⟨(listLen xs.toList).inhabited.exists_image⟩
  size_eq {xs} {_} h := by
    simpa using (listLen xs.toList).length_eq h

instance [Bytes S] {n : Nat} : Bytes (Vector S n) where
  bytes xs := sequenceBytes xs.toList
  spec xs := ⟨(listSpec xs.toList).mem,
    (listSpec xs.toList).only⟩

theorem list_count (xs : List S) (h : 0 < width S) :
    byteLength xs / width S = xs.length :=
  Nat.mul_div_cancel _ h

theorem list_zero_width (xs : List S) (h : width S = 0) : byteLength xs = 0 := by
  change xs.length * width S = 0
  rw [h, Nat.mul_zero]

end Silmaril.Blob
