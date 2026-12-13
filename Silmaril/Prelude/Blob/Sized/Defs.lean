module

public import Silmaril.Prelude.Blob.Operations.Thms
public import Init.Data.Vector.Basic

/-! # Sizes of relational byte images -/

@[expose] public section
namespace Silmaril.Blob

universe u v
variable {S : Type u} {T : Type v}

/-- An executable length, shared by all images of a given state. -/
class DynSized (S : Type u) [Image S] where
  byteLength : S → Nat
  inhabitedImage : ∀ s : S, HasImage s
  size_eq : ∀ {s : S} {b}, IsImage s b → length b = byteLength s

export DynSized (byteLength)

/-- Every state admits one or more representations, all of one fixed width. -/
class Sized (S : Type u) [Image S] where
  width : Nat
  inhabitedImage : ∀ s : S, HasImage s
  size_eq : ∀ {s : S} {b}, IsImage s b → length b = width

abbrev width (S : Type u) [Image S] [Sized S] := Sized.width (S := S)

instance [Image S] [Sized S] : DynSized S :=
  ⟨fun _ => width S, Sized.inhabitedImage, Sized.size_eq⟩

/-- Explicit constructor to avoid competing instance paths for fixed-size carriers. -/
@[instance_reducible] def DynSized.ofBytes [Image S] [Bytes S] : DynSized S :=
  ⟨fun s => (bytes s).size, fun s => ⟨⟨_, (Bytes.spec s).mem⟩⟩,
    fun h => ((Bytes.spec _).only h) ▸ length_ofBytes _⟩

instance : DynSized ByteArray := DynSized.ofBytes

@[instance_reducible] def Sized.ofBytes [Image S] [Bytes S] (n : Nat)
    (h : ∀ s : S, (bytes s).size = n) : Sized S :=
  ⟨n, DynSized.ofBytes.inhabitedImage, fun hs => (DynSized.ofBytes.size_eq hs).trans (h _)⟩

/-- The set of lengths realized by actual images. -/
def SizeSupport (S : Type u) [Image S] (n : Nat) : Prop :=
  ∃ s : S, ∃ b, IsImage s b ∧ length b = n

def SizeBound (S : Type u) [Image S] (bound : Nat) : Prop :=
  ∀ n, SizeSupport S n → n < bound

/-- Little-endian, with no implicit alignment. -/
def uint8Bytes (x : UInt8) : ByteArray := ⟨#[x]⟩

def uint16Bytes (x : UInt16) : ByteArray :=
  ⟨#[x.toUInt8, (x >>> 8).toUInt8]⟩

def uint32Bytes (x : UInt32) : ByteArray :=
  ⟨#[x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8,
     (x >>> 24).toUInt8]⟩

def uint64Bytes (x : UInt64) : ByteArray :=
  ⟨#[x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8,
     (x >>> 24).toUInt8, (x >>> 32).toUInt8, (x >>> 40).toUInt8,
     (x >>> 48).toUInt8, (x >>> 56).toUInt8]⟩

instance : Image UInt8 := imageOfBytes uint8Bytes
instance : Bytes UInt8 := Bytes.ofFn uint8Bytes
instance : Sized UInt8 := Sized.ofBytes 1 (fun _ => rfl)

instance : Image UInt16 := imageOfBytes uint16Bytes
instance : Bytes UInt16 := Bytes.ofFn uint16Bytes
instance : Sized UInt16 := Sized.ofBytes 2 (fun _ => rfl)

instance : Image UInt32 := imageOfBytes uint32Bytes
instance : Bytes UInt32 := Bytes.ofFn uint32Bytes
instance : Sized UInt32 := Sized.ofBytes 4 (fun _ => rfl)

instance : Image UInt64 := imageOfBytes uint64Bytes
instance : Bytes UInt64 := Bytes.ofFn uint64Bytes
instance : Sized UInt64 := Sized.ofBytes 8 (fun _ => rfl)

/-- Independent choices of images, packed in field order. -/
def Joined (P Q : Blob → Prop) (b : Blob) : Prop :=
  ∃ x y, P x ∧ Q y ∧ b = append x y

instance [Image S] [Image T] [Sized S] [Sized T] : Image (S × T) :=
  ⟨fun t => Joined (IsImage t.1) (IsImage t.2)⟩

def sequenceImage [Image S] : List S → Blob → Prop
  | [] => fun b => b = ofBytes ByteArray.empty
  | x :: xs => Joined (IsImage x) (sequenceImage xs)

instance [Image S] [Sized S] : Image (List S) := ⟨sequenceImage⟩

instance [Image S] [Sized S] {n : Nat} : Image (Vector S n) :=
  ⟨fun xs => sequenceImage xs.toList⟩

def sequenceBytes [Image S] [Bytes S] (xs : List S) : ByteArray :=
  concatBytes (xs.map bytes)

end Silmaril.Blob
