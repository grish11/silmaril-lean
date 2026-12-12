module

public import Init.Data.ByteArray.Basic
public import Init.Data.Float.Float
public import Silmaril.Prelude.Image.Defs
public import Silmaril.Prelude.SQLite.Real.Defs

/-! # Logical SQLite storage values

Use one tagged relation per carrier. A fixed storage kind is a constraint on
that relation. In particular, a byte representation does not confer a SQL kind.
-/

@[expose] public section

namespace Silmaril.SQLite

export Relational (Real)

namespace Relational.Real

/-- The executable binary64 value. -/
def toFloat (a : Real) : Float := Float.ofBits a.bits

/-- Checked conversion, also used for arithmetic results. -/
def ofFloat? (a : Float) : Option Real := ofBits a.toBits

/-- IEEE 754 arithmetic, returning `none` on NaN. This layer models binary64
operations, independently of SQL operator evaluation and coercions. -/
def add? (a b : Real) : Option Real := ofFloat? (toFloat a + toFloat b)
def sub? (a b : Real) : Option Real := ofFloat? (toFloat a - toFloat b)
def mul? (a b : Real) : Option Real := ofFloat? (toFloat a * toFloat b)
def div? (a b : Real) : Option Real := ofFloat? (toFloat a / toFloat b)

end Relational.Real

namespace Real

export Relational.Real (bits notNaN ofBits toFloat ofFloat? add? sub? mul? div?)

end Real

/-- Non-null storage values. TEXT uses Lean strings. Equality includes the tag. -/
inductive Value where
  | text (s : String)
  | blob (b : ByteArray)
  | real (r : Real)
  | integer (i : Int64)
  deriving DecidableEq

/-- SQL NULL is the value `none`. A state with no images is different. -/
abbrev Value? := Option Value

inductive Kind where
  | text | blob | real | integer
  deriving DecidableEq, Repr

def Value.kind : Value → Kind
  | .text _ => .text
  | .blob _ => .blob
  | .real _ => .real
  | .integer _ => .integer

abbrev Kind.Payload : Kind → Type
  | .text => String
  | .blob => ByteArray
  | .real => Real
  | .integer => Int64

def Kind.tag : (k : Kind) → k.Payload → Value
  | .text => Value.text
  | .blob => Value.blob
  | .real => Value.real
  | .integer => Value.integer

def Value.payload : (v : Value) → v.kind.Payload
  | .text s => s
  | .blob b => b
  | .real r => r
  | .integer i => i

universe u
variable {S : Type u}

abbrev Image (S : Type u) := Silmaril.Image Value S
abbrev Canon (S : Type u) [Image S] := Silmaril.Canon Value S
abbrev Image? (S : Type u) := Silmaril.Image Value? S
abbrev Canon? (S : Type u) [Image? S] := Silmaril.Canon Value? S

/-- Require this law when the two interpretations describe the same SQL observation.
It constrains every non-null member and leaves NULL membership open. -/
class NullableAgrees (S : Type u) [Image S] [Image? S] : Prop where
  some_iff : ∀ (s : S) (v : Value), IsImage s (some v) ↔ IsImage s v

/-- Explicit extension of an interpretation with no NULL images. -/
@[instance_reducible] def nullableImage (S : Type u) [Image S] : Image? S :=
  ⟨fun s v => match v with | some x => IsImage s x | none => False⟩

/-- Agreement certificate for the explicit lift, even for partial relations. -/
theorem nullableAgrees (S : Type u) [i : Image S] :
    @NullableAgrees S i (nullableImage S) :=
  letI := nullableImage S
  ⟨fun _ _ => Iff.rfl⟩

@[instance_reducible] def nullableCanon (S : Type u) [Image S] [Canon S] :
    @Silmaril.Canon Value? S (nullableImage S) :=
  letI := nullableImage S
  ⟨fun s => some (canon Value s), fun s v => by
    cases v <;> simp [IsImage, canon, ← Silmaril.Canon.spec]⟩

namespace Kind

/-- Membership allows other images, even with other tags. -/
abbrev IsImage (k : Kind) [SQLite.Image S] (s : S) (x : k.Payload) :=
  Silmaril.IsImage s (k.tag x)

/-- Uniqueness among *all* SQL images, including those of other kinds. -/
abbrev CanonImage (k : Kind) [SQLite.Image S] (s : S) (x : k.Payload) :=
  Silmaril.CanonImage s (k.tag x)

/-- A carrier-wide kind restriction. Existence and uniqueness are independent. -/
class Image (k : Kind) (S : Type u) [SQLite.Image S] : Prop where
  kind_eq : ∀ (s : S) {v : Value}, Silmaril.IsImage s v → v.kind = k

/-- Fixed kind for an already canonical SQL interpretation. -/
abbrev Canon (k : Kind) (S : Type u) [SQLite.Image S] [SQLite.Canon S] := k.Image S

/-- Explicit typed view for use with generic image and read APIs. -/
@[instance_reducible] def projectImage (k : Kind) (S : Type u) [SQLite.Image S] :
    Silmaril.Image k.Payload S := ⟨k.IsImage⟩

/-- Extract the payload without a default or a second choice of SQL value. -/
def value (k : Kind) [SQLite.Image S] [SQLite.Canon S] [k.Canon S] (s : S) : k.Payload :=
  let v := canon Value s
  have h : v.kind = k := Image.kind_eq s ((Silmaril.Canon.spec s v).2 rfl)
  h ▸ v.payload

end Kind

instance : Image Value := Silmaril.Image.ofFn id
instance : Canon Value := Silmaril.Canon.ofFn id
instance : Image? Value := nullableImage Value
instance : Canon? Value := nullableCanon Value
instance : NullableAgrees Value := nullableAgrees Value
instance : Image? Value? := Silmaril.Image.ofFn id
instance : Canon? Value? := Silmaril.Canon.ofFn id

instance : Image String := Silmaril.Image.ofFn Value.text
instance : Canon String := Silmaril.Canon.ofFn Value.text
instance : Kind.Image .text String := ⟨fun _ _ h => h ▸ rfl⟩
instance : Image? String := nullableImage String
instance : Canon? String := nullableCanon String
instance : NullableAgrees String := nullableAgrees String

instance : Image ByteArray := Silmaril.Image.ofFn Value.blob
instance : Canon ByteArray := Silmaril.Canon.ofFn Value.blob
instance : Kind.Image .blob ByteArray := ⟨fun _ _ h => h ▸ rfl⟩
instance : Image? ByteArray := nullableImage ByteArray
instance : Canon? ByteArray := nullableCanon ByteArray
instance : NullableAgrees ByteArray := nullableAgrees ByteArray

instance : Image Real := Silmaril.Image.ofFn Value.real
instance : Canon Real := Silmaril.Canon.ofFn Value.real
instance : Kind.Image .real Real := ⟨fun _ _ h => h ▸ rfl⟩
instance : Image? Real := nullableImage Real
instance : Canon? Real := nullableCanon Real
instance : NullableAgrees Real := nullableAgrees Real

instance : Image Int64 := Silmaril.Image.ofFn Value.integer
instance : Canon Int64 := Silmaril.Canon.ofFn Value.integer
instance : Kind.Image .integer Int64 := ⟨fun _ _ h => h ▸ rfl⟩
instance : Image? Int64 := nullableImage Int64
instance : Canon? Int64 := nullableCanon Int64
instance : NullableAgrees Int64 := nullableAgrees Int64

end Silmaril.SQLite
