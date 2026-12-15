module

public import Silmaril.Prelude.Blob.Length.Defs
public import Silmaril.Prelude.Blob.Algebra.Thms

/-! # Canonical lengths and concatenation of length-indexed strings -/

public section
namespace Silmaril

namespace Blob

universe u
variable {S : Type u} [Image S] [BlobLike S]

theorem preservesLength_iff (f : S → Nat) : PreservesLength f ↔ ∀ s, HasLen s (f s) :=
  ⟨fun h s => hasLen_iff_length.mpr (h.length_eq s),
    fun h => ⟨fun s => hasLen_iff_length.mp (h s)⟩⟩

theorem PreservesLength.eq_byteLength [DynSized S] {f : S → Nat} [h : PreservesLength f] (s : S) :
    f s = byteLength s :=
  (h.length_eq s).symm.trans (PreservesLength.length_eq s)

theorem PreservesLength.eq_width [Sized S] {n : Nat} [HasWidth S n]
    {f : S → Nat} [h : PreservesLength f] (s : S) : f s = n :=
  ((preservesLength_iff f).mp h s).unique (HasWidth.hasLen s)

theorem PreservesLength.eq_bytes_size [Bytes S] {f : S → Nat} [h : PreservesLength f] (s : S) :
    f s = (bytes s).size := by
  rw [← h.length_eq s, toBlob_eq_ofBytes, length_ofBytes]

theorem PreservesLength.add_of_append {f : S → Nat} [h : PreservesLength f] {a b c : S}
    (e : toBlob c = append (toBlob a) (toBlob b)) : f c = f a + f b := by
  rw [← h.length_eq c, e, length_append, h.length_eq a, h.length_eq b]

theorem PreservesLength.map_append [Append S] [PreservesAppend S]
    {f : S → Nat} [PreservesLength f] (a b : S) : f (a ++ b) = f a + f b :=
  PreservesLength.add_of_append (Blob.map_append a b)

theorem PreservesLength.map_mul [Mul S] [PreservesMul S]
    {f : S → Nat} [PreservesLength f] (a b : S) : f (a * b) = f a + f b :=
  PreservesLength.add_of_append (Blob.map_mul a b)

theorem PreservesLength.map_empty [EmptyCollection S] [PreservesEmpty S]
    {f : S → Nat} [h : PreservesLength f] : f ∅ = 0 := by
  rw [← h.length_eq, Blob.map_empty, length_empty]

theorem PreservesLength.map_one [One S] [PreservesOne S]
    {f : S → Nat} [h : PreservesLength f] : f 1 = 0 := by
  rw [← h.length_eq, Blob.map_one, one_eq_empty, length_empty]

@[simp] theorem size_toKnownBlob [DynSized S] (s : S) :
    (toKnownBlob s).size = byteLength s := rfl

@[simp] theorem blob_toKnownBlob [DynSized S] (s : S) :
    (toKnownBlob s).blob = toBlob s := rfl

@[simp] theorem blob_toFinBlob {n : Nat} (s : S) (h : HasLen s n) :
    (toFinBlob s h).blob = toBlob s := rfl

@[simp] theorem blob_toFixedBlob [Sized S] (n : Nat) [HasWidth S n] (s : S) :
    (toFixedBlob n s).blob = toBlob s := rfl

end Blob

namespace FinBlob

variable {l m n : Nat}

@[ext] theorem ext {a b : FinBlob n} (h : a.blob = b.blob) : a = b := by
  cases a; cases b; cases h; rfl

@[simp] theorem blob_cast (h : m = n) (a : FinBlob m) : (cast h a).blob = a.blob := rfl

@[simp] theorem cast_rfl (a : FinBlob n) : cast rfl a = a := rfl

@[simp] theorem blob_zero (n : Nat) : (0 : FinBlob n).blob = Blob.zero n := rfl

@[simp] theorem blob_append (a : FinBlob m) (b : FinBlob n) :
    (a ++ b).blob = Blob.append a.blob b.blob := rfl

theorem append_assoc (a : FinBlob l) (b : FinBlob m) (c : FinBlob n) :
    cast (Nat.add_assoc l m n) ((a ++ b) ++ c) = a ++ (b ++ c) :=
  ext (Blob.append_assoc _ _ _)

@[simp] theorem empty_append (a : FinBlob n) :
    cast (Nat.zero_add n) ((0 : FinBlob 0) ++ a) = a := ext (Blob.empty_append _)

@[simp] theorem append_empty (a : FinBlob n) : a ++ (0 : FinBlob 0) = a :=
  ext (Blob.append_empty _)

@[simp] theorem zero_append_zero (m n : Nat) :
    (0 : FinBlob m) ++ (0 : FinBlob n) = (0 : FinBlob (m + n)) :=
  ext (Blob.append_zero _ _)

end FinBlob

namespace KnownBlob

/-- The length certificate determines the stored size uniquely. -/
@[ext] theorem ext {a b : KnownBlob} (h : a.blob = b.blob) : a = b := by
  have e := a.length_eq.symm.trans ((congrArg Blob.length h).trans b.length_eq)
  cases a; cases b; cases h; cases e; rfl

@[simp] theorem fixed?_eq_none (a : KnownBlob) (n : Nat) :
    a.fixed? n = none ↔ a.size ≠ n := by simp [fixed?]

theorem fixed?_eq_some (a : KnownBlob) {n : Nat} (b : FinBlob n) :
    a.fixed? n = some b ↔ a.blob = b.blob := by
  have eqSize (h : a.blob = b.blob) :=
    a.length_eq.symm.trans ((congrArg Blob.length h).trans b.length_eq)
  simp [fixed?]
  exact ⟨fun ⟨_, h⟩ => congrArg FinBlob.blob h, fun h => ⟨eqSize h, FinBlob.ext h⟩⟩

@[simp] theorem ofSigma_toSigma (a : KnownBlob) : ofSigma a.toSigma = a := rfl

@[simp] theorem toSigma_ofSigma (a : Sigma FinBlob) : (ofSigma a).toSigma = a := rfl

@[simp] theorem toKnown_blob (a : KnownBlob) : Blob.toKnown a.blob = a := ext rfl

@[simp] theorem blob_toKnown (b : Blob) : (Blob.toKnown b).blob = b := rfl

theorem toKnownBlob_eq {S : Type _} [Blob.Image S] [BlobLike S] [Blob.DynSized S] (s : S) :
    Blob.toKnownBlob s = Blob.toKnown (Blob.toBlob s) := ext rfl

theorem ofSigma_toFinBlob {S : Type _} [Blob.Image S] [BlobLike S] [Blob.DynSized S]
    {n : Nat} (s : S) (h : Blob.HasLen s n) :
    ofSigma ⟨n, Blob.toFinBlob s h⟩ = Blob.toKnownBlob s := ext rfl

@[simp] theorem size_append (a b : KnownBlob) : (a ++ b).size = a.size + b.size := rfl

@[simp] theorem blob_append (a b : KnownBlob) :
    (a ++ b).blob = Blob.append a.blob b.blob := rfl

theorem mul_eq_append (a b : KnownBlob) : a * b = a ++ b := rfl

theorem one_eq_empty : (1 : KnownBlob) = ∅ := rfl

theorem append_assoc (a b c : KnownBlob) : (a ++ b) ++ c = a ++ (b ++ c) :=
  ext (Blob.append_assoc _ _ _)

@[simp] theorem empty_append (a : KnownBlob) : empty ++ a = a := ext (Blob.empty_append _)

@[simp] theorem append_empty (a : KnownBlob) : a ++ empty = a := ext (Blob.append_empty _)

instance : Blob.PreservesAppend KnownBlob := ⟨blob_append⟩
instance : Blob.PreservesMul KnownBlob := ⟨blob_append⟩
instance : Blob.PreservesEmpty KnownBlob := ⟨rfl⟩
instance : Blob.PreservesOne KnownBlob := ⟨rfl⟩

end KnownBlob

namespace Blob

variable {S : Type _} [Image S] [BlobLike S] [DynSized S]

theorem toKnownBlob_append [Append S] [PreservesAppend S] (a b : S) :
    toKnownBlob (a ++ b) = toKnownBlob a ++ toKnownBlob b :=
  KnownBlob.ext (map_append a b)

theorem toKnownBlob_mul [Mul S] [PreservesMul S] (a b : S) :
    toKnownBlob (a * b) = toKnownBlob a * toKnownBlob b :=
  KnownBlob.ext (map_mul a b)

theorem toKnownBlob_empty [EmptyCollection S] [PreservesEmpty S] :
    toKnownBlob (∅ : S) = ∅ := KnownBlob.ext map_empty

theorem toKnownBlob_one [One S] [PreservesOne S] :
    toKnownBlob (1 : S) = 1 := KnownBlob.ext map_one

end Blob
end Silmaril
