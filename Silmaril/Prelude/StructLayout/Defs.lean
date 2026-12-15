module

public import Silmaril.Prelude.ABI.Filling.Defs
public import Silmaril.Prelude.Blob.Sized.Thms
public import Silmaril.Prelude.Blob.Codec.Defs

/-! # Layouts of typed fields

The plan uses ordinal tags. Names are metadata and need not be unique.
A fixed field has a type-level width, including on an empty carrier.
-/

@[expose] public section

namespace Silmaril.StructLayout

/-- Executable choice of one valid image. Uniqueness is a separate property. -/
class Representative (T : Type) [Blob.Image T] where
  encode : T → ByteArray
  mem : ∀ t, Blob.IsImage t (Blob.ofBytes (encode t))

instance (priority := low) fromBytes {T : Type} [Blob.Image T] [Blob.Bytes T] :
    Representative T := ⟨Blob.bytes, fun t => (Blob.Bytes.spec t).mem⟩

inductive Mode where
  | fixed
  | dynamic

abbrev Mode.Input (S : Type) : Mode → Type
  | .fixed => Unit
  | .dynamic => S

def Mode.input {S : Type} : (m : Mode) → S → m.Input S
  | .fixed, _ => ()
  | .dynamic, s => s

abbrev Mode.Measure (T : Type) [Blob.Image T] : Mode → Type
  | .fixed => Blob.Sized T
  | .dynamic => Blob.DynSized T

structure Field (S : Type) (m : Mode) where
  name : String
  Ty : Type
  get : S → Ty
  [image : Blob.Image Ty]
  [repr : Representative Ty]
  measure : m.Measure Ty
  align : Nat
  positive : 0 < align

variable {S T : Type} {m : Mode}

namespace Field

def fixed (name : String) (get : S → T) [Blob.Image T] [Representative T] [Blob.Sized T]
    (align : Nat := 1) (positive : 0 < align := by decide) : Field S .fixed :=
  ⟨name, T, get, inferInstanceAs (Blob.Sized T), align, positive⟩

def dynamic (name : String) (get : S → T) [Blob.Image T] [Representative T] [Blob.DynSized T]
    (align : Nat := 1) (positive : 0 < align := by decide) : Field S .dynamic :=
  ⟨name, T, get, inferInstanceAs (Blob.DynSized T), align, positive⟩

/-- Adopting an ABI alignment requires evidence that the field width agrees. -/
def abi {A τ : Type} (name : String) (get : S → T) [Blob.Image T] [Representative T]
    [Blob.Sized T] (abi : A) (tag : τ) [ABI.Aligned abi τ]
    (_width_eq : Blob.width T = ABI.size abi tag) : Field S .fixed :=
  fixed name get (ABI.alignment abi tag) (ABI.alignment_pos abi tag)

def size : {m : Mode} → Field S m → m.Input S → Nat
  | .fixed, f, _ => f.measure.width
  | .dynamic, f, s => f.measure.byteLength (f.get s)

def placement (f : Field S m) (x : m.Input S) : OffsetSet.Placement.Field :=
  ⟨f.size x, f.align, f.positive⟩

def packed (f : Field S m) : Field S m := { f with align := 1, positive := by decide }

def codec (f : Field S m) : Blob.Codec f.Ty := ⟨f.repr.encode⟩

def encode (f : Field S m) (s : S) : ByteArray := f.codec.encode (f.get s)

def Valid (f : Field S m) (s : S) (b : Blob) : Prop :=
  f.image.IsImage (f.get s) b

end Field

structure Schema (S : Type) (m : Mode) where
  fields : List (Field S m)
  tailPad : Bool := true

abbrev Static (S : Type) := Schema S .fixed
abbrev Dynamic (S : Type) := Schema S .dynamic

namespace Schema

variable (L : Schema S m)

abbrev Index := Fin L.fields.length
def field (i : L.Index) : Field S m := L.fields[i.val]

def planAt (x : m.Input S) : ABI.Plan L.Index :=
  .ofFn (fun i => (L.field i).placement x) (List.finRange L.fields.length)

def plan (L : Static S) := L.planAt ()
def width (L : Static S) := L.plan.endOffset L.tailPad
def planFor (s : S) := L.planAt (m.input s)
def byteLength (s : S) := (L.planFor s).endOffset L.tailPad

def packed : Schema S m := ⟨L.fields.map Field.packed, false⟩

/-- Supply field bytes independently, and one buffer for each gap. -/
def assemble (s : S) (data : L.Index → ByteArray) (pad : Span → ByteArray) : ByteArray :=
  Blob.concatBytes (((L.planFor s).pieces L.tailPad).map
    (Sum.elim (fun x => data x.1) pad))

def encode (s : S) : ByteArray :=
  L.assemble s (fun i => (L.field i).encode s) (fun gap => Blob.zeros gap.length)

/-- Every field must be a valid image. Only the total length constrains the gaps. -/
def Valid (s : S) (b : Blob) : Prop :=
  b.length = L.byteLength s ∧ ∀ i r, (i, r) ∈ (L.planFor s).rows →
    ∃ a, Blob.segment r.span b a ∧ (L.field i).Valid s a

@[instance_reducible] def fullImage : Blob.Image S := ⟨L.Valid⟩
@[instance_reducible] def image : Blob.Image S := Blob.imageOfBytes L.encode
@[instance_reducible] def bytes : @Blob.Bytes S L.image := Blob.Bytes.ofFn L.encode

end Schema

/-- The selected ABI and representation policy are part of the carrier. -/
structure Full (L : Schema S m) where
  value : S

structure Canonical (L : Schema S m) where
  value : S

variable {L : Schema S m}

instance : Blob.Image (Full L) := ⟨fun x => L.Valid x.value⟩
instance : Blob.Image (Canonical L) := Blob.imageOfBytes (L.encode ∘ Canonical.value)
instance : Blob.Bytes (Canonical L) := Blob.Bytes.ofFn (L.encode ∘ Canonical.value)

/-- A layout for an existing interpretation must respect *all* its images
and compute its designated representative. -/
class StaticStruct (S : Type) [Blob.Image S] [Blob.Sized S] [Representative S] where
  layout : Static S
  width_eq : Blob.width S = layout.width
  encode_eq : ∀ s, Representative.encode s = layout.encode s
  valid : ∀ {s b}, Blob.IsImage s b → layout.Valid s b

class DynamicStruct (S : Type) [Blob.Image S] [Blob.DynSized S] [Representative S] where
  layout : Dynamic S
  length_eq : ∀ s, Blob.byteLength s = layout.byteLength s
  encode_eq : ∀ s, Representative.encode s = layout.encode s
  valid : ∀ {s b}, Blob.IsImage s b → layout.Valid s b

/-- Singleton fixed representation with no outer padding. The image can
still select just one of several valid representations of a nested field. -/
class PackedStruct (S : Type) [Blob.Image S] extends BlobLike S, Blob.Sized S where
  layout : Static S
  width_eq : width = layout.width
  noPadding : layout.plan.padding layout.tailPad = []
  encode_eq : ∀ s, value s = Blob.ofBytes (layout.encode s)

end Silmaril.StructLayout
