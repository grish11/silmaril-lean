module

public import Silmaril.Prelude.Blob.Set.Defs
public import Silmaril.Prelude.Image.Partial.Defs
public import Silmaril.Prelude.Read.Defs
public import Silmaril.Prelude.Span.Defs

/-! # Abstract byte strings and executable representations -/

@[expose] public section

namespace Silmaril

universe u v

/-- Total, singleton byte interpretation. A concrete `Blob.Bytes` provider suffices. -/
class BlobLike (S : Type u) [Image Blob S] extends Canon Blob S

/-- Opt in using an abstract evaluator. No inverse instance creates a search cycle. -/
@[instance_reducible] def BlobLike.ofCanon {S : Type u} [Image Blob S] [c : Canon Blob S] :
    BlobLike S := { toCanon := c }

/-- A direct coercion. The ordinary identity and explicit user coercions take precedence. -/
instance (priority := low) BlobLike.toCoeTC {S : Type u} [Image Blob S] [BlobLike S] :
    CoeTC S Blob := ⟨canon Blob⟩

/-- At most one abstract byte string, with an evaluator for presence or absence. -/
abbrev BlobLike? (S : Type u) [Image Blob S] := PartialCanon Blob S

namespace Blob

variable {S : Type u} {T : Type v}

abbrev Image (S : Type u) := Silmaril.Image Blob S
abbrev Canon (S : Type u) [Image S] := Silmaril.Canon Blob S
abbrev HasImage [Image S] (s : S) := Silmaril.HasImage Blob s
abbrev NoImage [Image S] (s : S) := Silmaril.NoImage Blob s
abbrev IsAtom [Image S] (s : S) := Silmaril.IsAtom Blob s
abbrev IsCanon [Image S] (s : S) := Silmaril.IsCanon Blob s
abbrev IsImage [Image S] (s : S) (v : Blob) := Silmaril.IsImage s v
abbrev CanonImage [Image S] (s : S) (v : Blob) := Silmaril.CanonImage s v
abbrev ImageEq [Image S] [Image T] (a : S) (b : T) := Silmaril.ImageEq Blob a b
abbrev ValEq [Image S] [Image T] (a : S) (b : T) := Silmaril.ValEq Blob a b

/-- Also works with a bare canonical evaluator, without installing a coercion. -/
abbrev toBlob [Image S] [Canon S] (s : S) : Blob := canon Blob s
abbrev toBlob? [Image S] [BlobLike? S] (s : S) : Option Blob := canon? Blob s

/-- Agreement for every input of the selected regular coercion.
A dependent coercion can override it at a particular input. -/
class CoeAgrees (S : Type u) [Image S] [Canon S] [CoeTC S Blob] : Prop where
  coe_eq : ∀ s : S, CoeTC.coe (β := Blob) s = toBlob s

instance [Image S] [BlobLike S] : @CoeAgrees S _ _ BlobLike.toCoeTC := ⟨fun _ => rfl⟩

/-- Agreement for the actual cast at `s`, including a selected `CoeDep`. -/
class CoeAgreesAt [Image S] [Canon S] (s : S) [cast : CoeT S s Blob] : Prop where
  coe_eq : @CoeT.coe S s Blob cast = toBlob s

/-- Specialize a regular certificate only to the cast it describes. -/
instance CoeAgrees.toAt [Image S] [Canon S] [c : CoeTC S Blob] [CoeAgrees S] (s : S) :
    @CoeAgreesAt S _ _ s ⟨@CoeTC.coe S Blob c s⟩ := ⟨CoeAgrees.coe_eq s⟩

/-- The coercion installed by the trait uses its own canonical evaluator. -/
theorem coe_eq_toBlob [Image S] [BlobLike S] (s : S) : (s : Blob) = toBlob s := rfl

/-- Use this equation when the caller selects a potentially dependent cast. -/
theorem coe_eq_toBlob_at [Image S] [Canon S] (s : S) [CoeT S s Blob] [CoeAgreesAt s] :
    (s : Blob) = toBlob s := CoeAgreesAt.coe_eq

instance : Image BlobSet := ⟨fun s b => s.byteSet b.out⟩
instance : Image Blob? := ⟨fun s b => s.byteSet b.out⟩
instance : Image Blobs := ⟨fun s b => s.byteSet b.out⟩

instance : Image Blob := Silmaril.Image.ofFn id
instance : BlobLike Blob := { toCanon := Silmaril.Canon.ofFn id }

/-- An executable provider certifies the unique abstract image of its carrier.
There is deliberately no provider recovering bytes from an arbitrary erased blob. -/
class Bytes (S : Type u) [Image S] where
  bytes : S → ByteArray
  spec : ∀ s, CanonImage s (ofBytes (bytes s))

export Bytes (bytes)

@[instance_reducible] def Bytes.toCanon [Image S] [Bytes S] : Canon S where
  value s := ofBytes (bytes s)
  spec s v := (Bytes.spec s).iff_eq v

instance Bytes.toBlobLike [Image S] [Bytes S] : BlobLike S := { toCanon := Bytes.toCanon }

/-- The graph for a carrier with a concrete byte representation. -/
@[instance_reducible] def imageOfBytes (f : S → ByteArray) : Image S :=
  Silmaril.Image.ofFn fun s => ofBytes (f s)

@[instance_reducible] def Bytes.ofFn (f : S → ByteArray) : @Bytes S (imageOfBytes f) :=
  letI := imageOfBytes f
  ⟨f, fun _ => ⟨rfl, id⟩⟩

instance : Image ByteArray := imageOfBytes id
instance : Bytes ByteArray := Bytes.ofFn id

abbrev Range := ReadRange Blob Blob
abbrev Read [Image S] [Image T] (R : Range) (a : S) (b : T) := Silmaril.Read R a b
abbrev ReadAll [Image S] [Image T] (R : Range) (a : S) (b : T) := Silmaril.ReadAll R a b
abbrev ReadBoth [Image S] [Image T] (R : Range) (a : S) (b : T) := Silmaril.ReadBoth R a b

/-- Extract `[start, start + length)`. An empty span at the end fits.
Return `none` for any overrun, including an empty span beyond the end. -/
def segment? (span : Span) (b : ByteArray) : Option ByteArray :=
  if span.Fits b.size then some (b.extract span.start span.stop) else none

/-- The relation corresponding to the checked extraction. Only proofs use `Blob.out`. -/
def segment (span : Span) : Range :=
  fun a b => segment? span a.out = some b.out

end Blob
end Silmaril
