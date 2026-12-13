module

import Silmaril.Prelude.SQLite.Thms
import Silmaril.Prelude.Blob.Codec.Thms
meta import Silmaril.Prelude.SQLite.Defs

namespace Silmaril.SQLite.Examples

example : Kind.Canon .text String := inferInstance
example : Kind.Canon .blob ByteArray := inferInstance
example : Kind.Canon .integer Int64 := inferInstance
example : Kind.Canon .real Real := inferInstance
example : Canon Value := inferInstance
example : Canon? Value? := inferInstance
example (v : Value) : canon Value? v = some v := rfl
example (i : Int64) : canon Value? i = some (.integer i) := rfl
example : CanonImage (none : Value?) (none : Value?) := Silmaril.Canon.image _

example : NullableAgrees Value := inferInstance
example : NullableAgrees String := inferInstance
example : NullableAgrees ByteArray := inferInstance
example : NullableAgrees Real := inferInstance
example : NullableAgrees Int64 := inferInstance

section Partial

-- The non-null interpretation is partial, even though the nullable one is total.
local instance : Image Value? := ⟨fun s v => some v = s⟩
local instance : NullableAgrees Value? := ⟨fun _ _ => Iff.rfl⟩

example : ¬ HasImage Value (none : Value?) :=
  (NullableAgrees.canon?_eq_none_iff _).1 rfl

example (v : Value) : IsImage (some v) v :=
  (NullableAgrees.canon?_eq_some_iff _ _).1 rfl

end Partial

-- The cell denotes an integer. Its decimal encoding is a separate byte carrier.
structure Cell where
  number : Int64

private def decimal : Blob.Codec Cell := ⟨fun c => (toString c.number).toUTF8⟩

local instance : Image Cell := Silmaril.Image.ofFn fun (c : Cell) => Value.integer c.number
local instance : Canon Cell := Silmaril.Canon.ofFn fun (c : Cell) => Value.integer c.number
local instance : Kind.Image .integer Cell := ⟨fun _ _ h => h ▸ rfl⟩

section Lift

local instance : Image? Cell := nullableImage Cell
local instance : Canon? Cell := nullableCanon Cell
local instance : NullableAgrees Cell := nullableAgrees Cell

example (c : Cell) : canon Value? c = some (.integer c.number) :=
  NullableAgrees.canon?_eq_some c

end Lift

section Incompatible

-- Both evaluators certify their own relation, but their tags disagree.
private def asBlob (c : Cell) : Value? := some (.blob (decimal.encode c))
local instance : Image? Cell := Silmaril.Image.ofFn asBlob
local instance : Canon? Cell := Silmaril.Canon.ofFn asBlob

example : ¬ NullableAgrees Cell := fun h =>
  letI := h
  Value.noConfusion (Option.some.inj (NullableAgrees.canon?_eq_some (Cell.mk 0)))

end Incompatible

example (c : Cell) : Blob.Serialize decimal c (decimal.pack c) := decimal.serialize_pack c
example (c : Cell) : Blob.ValEq (decimal.pack c) (decimal.encode c) :=
  (Blob.valEq_iff_bytes_eq _ _).2 rfl
example (c : Cell) : ValEq Value c c.number := valEq_iff_canon_eq.2 rfl
example (c : Cell) : Kind.integer.CanonImage c c.number := Kind.integer.canonImage_value c
example (c : Cell) (b : ByteArray) : ¬ Kind.blob.IsImage c b := fun h =>
  Kind.noConfusion (Kind.CanonImage.kind_eq (Kind.integer.canonImage_value c) h)

example (c : Cell) : Kind.integer.value c = c.number := rfl

example (c : Cell) : @IsCanon Cell Int64 (Kind.integer.projectImage Cell) c := by
  letI := Kind.integer.projectImage Cell
  letI := Kind.integer.projectCanon Cell
  infer_instance

example (c : Cell) :
    (Kind.integer.canonOfProject Cell (Kind.integer.projectCanon Cell)).value c = canon Value c :=
  Silmaril.Canon.value_unique _ _ c

-- Typeclass search must not promote an arbitrary byte provider to SQL BLOB.
example (S : Type) [Blob.Image S] [Blob.Bytes S] : True := by
  fail_if_success have : Image S := inferInstance
  trivial

example : True := by
  fail_if_success have : Blob.Image Cell := inferInstance
  fail_if_success have : Image (Blob.Encoded decimal) := inferInstance
  fail_if_success have : Kind.Image .blob Cell := inferInstance
  trivial

-- An arbitrary relation can have images of multiple kinds, even if its
-- projection to one kind is a singleton.
local instance : Image Unit := ⟨fun _ v => v = .integer 0 ∨ v = .blob ByteArray.empty⟩

example : Kind.integer.IsImage () 0 ∧ Kind.blob.IsImage () ByteArray.empty :=
  ⟨.inl rfl, .inr rfl⟩

example : ¬ Kind.integer.CanonImage () 0 := fun h =>
  Kind.noConfusion (Kind.CanonImage.kind_eq (l := .blob) (y := ByteArray.empty) h (.inr rfl))

example : Real.ofBits 0x7ff8000000000001 = none := by decide
example : Real.ofBits 0xfff0000000000001 = none := by decide
example : (Real.ofBits 0x7ff0000000000000).isSome := by decide
example : (Real.ofBits 0xfff0000000000000).isSome := by decide
example : Real.ofBits 0 ≠ Real.ofBits 0x8000000000000000 := by decide

private def zero : Real := ⟨0, by decide⟩
private def inf : Real := ⟨0x7ff0000000000000, by decide⟩

example : zero.div? zero = none := by decide +kernel
example : inf.sub? inf = none := by decide +kernel

#guard (inf.add? zero).map Real.bits == some inf.bits
#guard (inf.mul? zero).isNone
#guard (zero.div? zero).isNone

end Silmaril.SQLite.Examples
