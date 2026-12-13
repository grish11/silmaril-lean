module

public import Init.Data.Erased
public import Init.Data.ByteArray.Basic
public import Silmaril.Prelude.Image.Partial.Defs
public import Silmaril.Prelude.Read.Defs
public import Silmaril.Prelude.Span.Defs

/-! # Abstract byte strings and executable representations -/

@[expose] public section

namespace Silmaril

/-- The bytes survive in the logic. Compiled code cannot project them from this value. -/
abbrev Blob := Erased ByteArray

universe u v

/-- Total, singleton byte interpretation. A concrete `Blob.Bytes` provider suffices. -/
abbrev BlobLike (S : Type u) [Image Blob S] := Canon Blob S

/-- At most one abstract byte string, with an evaluator for presence or absence. -/
abbrev BlobLike? (S : Type u) [Image Blob S] := PartialCanon Blob S

namespace Blob

variable {S : Type u} {T : Type v}

abbrev ofBytes (b : ByteArray) : Blob := Erased.mk b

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

/-- Explicit conversions avoid imposing a global coercion on unrelated carriers. -/
abbrev toBlob [Image S] [BlobLike S] (s : S) : Blob := canon Blob s
abbrev toBlob? [Image S] [BlobLike? S] (s : S) : Option Blob := canon? Blob s

instance : Image Blob := Silmaril.Image.ofFn id
instance : Canon Blob := Silmaril.Canon.ofFn id

/-- An executable provider certifies the unique abstract image of its carrier.
There is deliberately no provider recovering bytes from an arbitrary erased blob. -/
class Bytes (S : Type u) [Image S] where
  bytes : S → ByteArray
  spec : ∀ s, CanonImage s (ofBytes (bytes s))

export Bytes (bytes)

instance Bytes.toCanon [Image S] [Bytes S] : Canon S where
  value s := ofBytes (bytes s)
  spec s v := (Bytes.spec s).iff_eq v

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

/-- The relation corresponding to the checked extraction. Only proofs use `Erased.out`. -/
def segment (span : Span) : Range :=
  fun a b => segment? span a.out = some b.out

end Blob
end Silmaril
