module

public import Silmaril.Formats.Sqlite.File.Header.Fields.Thms
public import Silmaril.Prelude.OffsetSet.Category.Thms

/-! # SQLite file header fields as offset-set objects -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw

open CategoryTheory
open OffsetSet (DisjointObj FiniteObj SetObj)

/-- Every raw header has the same field boundaries, even if validation fails. -/
abbrev fieldObject : DisjointObj := DisjointObj.of Raw
abbrev finiteFieldObject : FiniteObj := DisjointObj.toFinite.obj fieldObject
abbrev fieldSetObject : SetObj := DisjointObj.toSet.obj fieldObject

theorem fieldSetObject_mem (h : Raw) (s : Span) :
    s ∈ fieldSetObject.pairs h ↔ ∃ f : Field, f.span = s :=
  Field.mem_rows s

theorem normalize_fields (h : Raw) :
    (DisjointObj.normalize fieldObject).hom.fn h = fieldLayout := rfl

namespace Validated

abbrev fieldObject : DisjointObj := DisjointObj.of Validated

/-- Dropping the validation evidence preserves all 23 offsets and sizes. -/
def forgetValidation : fieldObject ⟶ Raw.fieldObject :=
  DisjointObj.homMk Validated.raw (fun _ => rfl)

theorem forgetValidation_normalize :
    forgetValidation ≫ DisjointObj.normalize Raw.fieldObject = DisjointObj.normalize fieldObject :=
  DisjointObj.normalize_unique _

end Validated
end Silmaril.Formats.Sqlite.File.Header.Raw
