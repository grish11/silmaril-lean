module

public import Silmaril.Prelude.Blob.Sized.Thms

/-! # Lengths of canonical byte strings

Only the lengths are available to executable code. Neither refinement supplies a
`Blob.Bytes` instance. The conversion from a bare `Blob` needs its logical length.
-/

@[expose] public section

namespace Silmaril

/-- An abstract byte string of exactly `n` bytes. -/
structure FinBlob (n : Nat) where
  blob : Blob
  length_eq : blob.length = n

/-- A byte string with a stored, executable length. -/
structure KnownBlob where
  size : Nat
  blob : Blob
  length_eq : blob.length = size

namespace Blob

universe u
variable {S : Type u} [Image S]

/-- A carrier's chosen measure commutes with its canonical interpretation. -/
class PreservesLength [BlobLike S] (len : S → Nat) : Prop where
  length_eq : ∀ s, length (toBlob s) = len s

instance [BlobLike S] [DynSized S] : PreservesLength (byteLength (S := S)) :=
  ⟨fun s => DynSized.size_eq (Silmaril.Canon.image s).mem⟩

instance : PreservesLength ByteArray.size := ⟨length_ofBytes⟩

/-- Install a measure locally without introducing another global path to `DynSized`. -/
@[instance_reducible] def DynSized.ofLength [BlobLike S] (len : S → Nat) [PreservesLength len] :
    DynSized S where
  byteLength := len
  inhabitedImage s := (Silmaril.Canon.image s).isCanon.toHasImage
  size_eq h := (hasLen_iff_length.mpr (PreservesLength.length_eq _)).length_eq h

/-- A type-level width, even for an uninhabited carrier. `HasLen s n` is value-specific. -/
class HasWidth (S : Type u) [Image S] [Sized S] (n : Nat) : Prop where
  width_eq : width S = n

instance [Sized S] : HasWidth S (no_index (width S)) := ⟨rfl⟩

theorem HasWidth.hasLen [Sized S] {n : Nat} [HasWidth S n] (s : S) : HasLen s n :=
  HasWidth.width_eq (S := S) (n := n) ▸ hasLen_width s

noncomputable def toKnown (b : Blob) : KnownBlob := ⟨length b, b, rfl⟩

def toKnownBlob [BlobLike S] [DynSized S] (s : S) : KnownBlob :=
  ⟨byteLength s, toBlob s, PreservesLength.length_eq s⟩

def toFinBlob [BlobLike S] {n : Nat} (s : S) (h : HasLen s n) : FinBlob n :=
  ⟨toBlob s, hasLen_iff_length.mp h⟩

def toFixedBlob [BlobLike S] [Sized S] (n : Nat) [HasWidth S n] (s : S) : FinBlob n :=
  toFinBlob s (HasWidth.hasLen s)

-- Terminal, non-chaining coercions avoid alternative paths to the canonical Blob.
instance (priority := low) [BlobLike S] [DynSized S] (s : S) : CoeDep S s KnownBlob :=
  ⟨toKnownBlob s⟩

instance (priority := low) [BlobLike S] [Sized S] {n : Nat} [HasWidth S n] (s : S) :
    CoeDep S s (FinBlob n) := ⟨toFixedBlob n s⟩

end Blob

namespace FinBlob

variable {m n : Nat}

instance : Blob.Image (FinBlob n) := Image.ofFn blob
instance : BlobLike (FinBlob n) := { toCanon := Canon.ofFn blob }
instance : Blob.Sized (FinBlob n) where
  width := n
  inhabitedImage a := ⟨⟨a.blob, rfl⟩⟩
  size_eq {a} {_} h := (congrArg Blob.length h).trans a.length_eq

/-- Inline reindexing so that an intermediate logical length need not be computed. -/
@[macro_inline] def cast (h : m = n) (a : FinBlob m) : FinBlob n := ⟨a.blob, a.length_eq.trans h⟩

/-- The width determines the number of zero bytes. -/
def zero (n : Nat) : FinBlob n := ⟨Blob.zero n, Blob.length_zero n⟩

instance : Zero (FinBlob n) := ⟨zero n⟩

/-- Construct only the erased image, so concatenation never recovers bytes at runtime. -/
def append (a : FinBlob m) (b : FinBlob n) : FinBlob (m + n) :=
  ⟨Blob.ofBytes (a.blob.out ++ b.blob.out),
    (Blob.length_append a.blob b.blob).trans (by rw [a.length_eq, b.length_eq])⟩

instance : HAppend (FinBlob m) (FinBlob n) (FinBlob (m + n)) := ⟨append⟩

end FinBlob

namespace KnownBlob

instance : Blob.Image KnownBlob := Image.ofFn blob
instance : BlobLike KnownBlob := { toCanon := Canon.ofFn blob }
instance : Blob.DynSized KnownBlob where
  byteLength := size
  inhabitedImage a := ⟨⟨a.blob, rfl⟩⟩
  size_eq {a} {_} h := (congrArg Blob.length h).trans a.length_eq

instance : Blob.PreservesLength size := ⟨length_eq⟩

def fixed (a : KnownBlob) : FinBlob a.size := ⟨a.blob, a.length_eq⟩

/-- Check the stored size without reading the payload. -/
def fixed? (a : KnownBlob) (n : Nat) : Option (FinBlob n) :=
  if h : a.size = n then some (a.fixed.cast h) else none

def toSigma (a : KnownBlob) : Sigma FinBlob := ⟨a.size, a.fixed⟩

def ofSigma (a : Sigma FinBlob) : KnownBlob := ⟨a.1, a.2.blob, a.2.length_eq⟩

def empty : KnownBlob := ofSigma ⟨0, FinBlob.zero 0⟩

def append (a b : KnownBlob) : KnownBlob := ofSigma ⟨a.size + b.size, a.fixed ++ b.fixed⟩

instance : EmptyCollection KnownBlob := ⟨empty⟩
instance : One KnownBlob := ⟨empty⟩
instance : Append KnownBlob := ⟨append⟩
instance : Mul KnownBlob := ⟨append⟩

end KnownBlob
end Silmaril
