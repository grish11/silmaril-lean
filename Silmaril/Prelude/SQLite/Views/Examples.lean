module

import Silmaril.Prelude.SQLite.Abstract.Thms
import Silmaril.Prelude.Blob.Facts.Thms

namespace Silmaril.SQLite.Examples

example : IsNull (none : Value?) := inferInstance
example : NoImage Value (none : Value?) := inferInstance
example : NoImage Value (none : Number?) := inferInstance
example : NullableAgrees Value? := inferInstance
example (v : Value?) : IsNull v ↔ v = none := isNull_iff_bare
example (n : Number?) : IsNull n ↔ n = none := isNull_iff_bare
example (n : Number?) : IsNull n ↔ NoImage Value n := isNull_iff_noImage

example : TextLike String := inferInstance
example : BlobLike ByteArray := inferInstance
example : IntegerLike Int64 := inferInstance
example : RealLike Real := inferInstance
example : NumberLike? Number := inferInstance
example : NumberLike? Int64 := inferInstance
example : NumberLike? Real := inferInstance
example : IntegerLike? Number? := inferInstance
example : RealLike? Number? := inferInstance
example (n : Number) : number? n = some (number n) := number?_eq_some_number n
example (n : Number?) : number? n = none ↔ IsNull n := number?_eq_none_iff
example (i : Int64) : Kind.integer.value? i = some (Kind.integer.value i) :=
  Kind.value?_eq_some_value i

example (n : Number?) (i : Int64) (r : Real) (h : Kind.integer.value? n = some i) :
    Kind.real.value? n ≠ some r := fun g => Kind.noConfusion (Kind.kind_eq_of_some h g)

-- Failure of one projection alone does not imply NULL.
example : Kind.text.value? (Value.integer 7) = none := rfl
example : ¬ IsNull (Value.integer 7) := fun h => by cases h.mem
example : Silmaril.BlobLike? Value := inferInstance
example : Silmaril.BlobLike? Value? := inferInstance
example : Blob.NoImage (Value.integer 7) := (canon?_eq_none_iff _).1 rfl
example : Blob.NoImage (none : Value?) := (canon?_eq_none_iff _).1 rfl
example (b : ByteArray) : Blob.ValEq (Value.blob b) b :=
  ((canon?_eq_some_iff _ _).1 rfl).valEq (Blob.Bytes.spec b)

-- Erase just the BLOB payload. Logical equality survives the conversion.
example : Silmaril.BlobLike? AbstractValue := inferInstance
example (a : AbstractValue) : IsCanon Value a := inferInstance
example (v : Value) : ValEq Value v.eraseBlob v :=
  v.eraseBlob_canonImage.valEq (Silmaril.Canon.image v)
example : True := by
  fail_if_success have : ValueLike AbstractValue := inferInstance
  trivial

-- Two states can have the same SQL NULL observation and different metadata.
structure Slot where
  data : Option String
  token : Nat

private def observe (s : Slot) : Value? := s.data.map Value.text
local instance : Image? Slot := Silmaril.Image.ofFn observe
local instance : ValueLike? Slot := Silmaril.Canon.ofFn observe
local instance : BareNull Slot := ⟨⟨none, 0⟩, Silmaril.Canon.image _⟩
local instance : Kind.text.OrNull Slot :=
  ⟨fun ⟨x, _⟩ _ h => by cases x <;> cases h; rfl⟩

example (s : Slot) : Kind.text.value? s = none ↔ IsNull s := Kind.value?_eq_none_iff

example : ¬ UniqueNulls Slot := fun h =>
  let e := h.unique (s := ⟨none, 0⟩) (t := ⟨none, 1⟩) (isNull_iff.2 rfl) (isNull_iff.2 rfl)
  Nat.noConfusion (congrArg Slot.token e)

end Silmaril.SQLite.Examples
