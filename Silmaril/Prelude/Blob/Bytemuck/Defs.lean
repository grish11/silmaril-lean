module

public import Silmaril.Prelude.Blob.Sized.Thms

/-! # Logical byte-pattern laws. These assert nothing about native memory. -/

@[expose] public section
namespace Silmaril.Blob

universe u v

/-- Every byte of every state is determined, including any padding. -/
class NoUninit (S : Type u) [Image S] [Sized S] : Prop where
  unique : ∀ s : S, IsAtom s

/-- Two representations of this state differ at a byte position. -/
def VariesAt {S : Type u} [Image S] [Sized S] (s : S) (i : Fin (width S)) : Prop :=
  ∃ a b : Blob, IsImage s a ∧ IsImage s b ∧ a.out[i.val]? ≠ b.out[i.val]?

/-- Positions with unspecified bytes are state-independent. This imposes
no independence between bytes or claim about machine layout. -/
class ConstantPadding (S : Type u) [Image S] [Sized S] : Prop where
  same : ∀ (s t : S) (i : Fin (width S)), VariesAt s i ↔ VariesAt t i

/-- Surjectivity of the relation at each realized length. -/
class AnyBitPattern (S : Type u) [Image S] [Sized S] : Prop where
  covers : ∀ b, SizeSupport S (length b) → ∃ s : S, IsImage s b

/-- Some state admits the all-zero pattern of the declared width. -/
class Zeroable (S : Type u) [Image S] [Sized S] : Prop where
  witness : ∃ s : S, IsImage s (zero (width S))

/-- An executable byte provider with coverage of every supported pattern. -/
class Pod (S : Type u) [Image S] [Sized S] [Bytes S] : Prop extends AnyBitPattern S

/-- A bijection onto an inclusive, nonempty interval of a chosen integer carrier.
The field `code` preserves byte images. `rank` gives the integer interpretation. -/
class Contiguous (S : Type u) (I : Type v) [Image S] [Image I] [Sized S] [Sized I]
    [Bytes I] (rank : I → Int) where
  lower : Int
  upper : Int
  ordered : lower ≤ upper
  code : S → I
  sameImage : ∀ s, ImageEq s (code s)
  faithful : ∀ i j, rank i = rank j → i = j
  distinct : ∀ i j : I, bytes i = bytes j → i = j
  injective : ∀ s t, code s = code t → s = t
  range_eq : ∀ n, (∃ s, rank (code s) = n) ↔ lower ≤ n ∧ n ≤ upper

/-- A singleton state admitting every choice of padding bytes. -/
structure Padding (n : Nat) where
  deriving Inhabited

instance {n : Nat} : Image (Padding n) := ⟨fun _ b => length b = n⟩

instance {n : Nat} : Sized (Padding n) :=
  ⟨n, fun _ => ⟨⟨zero n, length_zero n⟩⟩, id⟩

/-- All concrete byte arrays of a specified length, including zero. -/
structure FixedBytes (n : Nat) where
  data : ByteArray
  size_eq : data.size = n

instance {n : Nat} : Image (FixedBytes n) := imageOfBytes FixedBytes.data
instance {n : Nat} : Bytes (FixedBytes n) := Bytes.ofFn FixedBytes.data
instance {n : Nat} : Sized (FixedBytes n) := Sized.ofBytes n FixedBytes.size_eq

end Silmaril.Blob
