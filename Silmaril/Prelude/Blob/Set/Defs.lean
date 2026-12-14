module

public import Init.Classical
public import Init.Data.ByteArray.Basic
public import Init.Ext

/-! # Abstract languages of byte strings

The predicate and all refinement proofs are erased. No constructor retains a
buffer at run time. Only a separate executable provider can supply one.
-/

@[expose] public section

namespace Silmaril

structure BlobSet where
  byteSet : ByteArray → Prop

structure Blob extends BlobSet where
  singleton : ∃ b, (b = ·) = byteSet

structure Blob? extends BlobSet where
  unique : ∀ {a b}, byteSet a → byteSet b → a = b

structure Blobs extends BlobSet where
  nonempty : ∃ b, byteSet b

instance : Coe Blob BlobSet := ⟨Blob.toBlobSet⟩
instance : Coe Blob? BlobSet := ⟨Blob?.toBlobSet⟩
instance : Coe Blobs BlobSet := ⟨Blobs.toBlobSet⟩
instance : Membership ByteArray BlobSet := ⟨BlobSet.byteSet⟩

namespace Blob

@[macro_inline] def ofBytes (b : ByteArray) : Blob := ⟨⟨(b = ·)⟩, b, rfl⟩

noncomputable def out (b : Blob) : ByteArray := Classical.choose b.singleton

theorem out_spec (b : Blob) : (b.out = ·) = b.byteSet :=
  Classical.choose_spec b.singleton

@[simp] theorem out_ofBytes (b : ByteArray) : (ofBytes b).out = b :=
  cast (congrFun (out_spec (ofBytes b)) b).symm rfl

@[simp] theorem ofBytes_out (b : Blob) : ofBytes b.out = b := by
  obtain ⟨⟨p⟩, h⟩ := b
  simp only [ofBytes, Blob.mk.injEq, BlobSet.mk.injEq]
  exact Classical.choose_spec h

@[ext] theorem out_inj {a b : Blob} (h : a.out = b.out) : a = b := by
  rw [← ofBytes_out a, ← ofBytes_out b, h]

@[simp] theorem ofBytes_inj {a b : ByteArray} : ofBytes a = ofBytes b ↔ a = b :=
  ⟨fun h => by simpa using congrArg out h, congrArg ofBytes⟩

end Blob
end Silmaril
