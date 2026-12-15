module

public import Silmaril.Prelude.Layout.Defs
public import Silmaril.Prelude.Layout.Alignment.Thms
public import Silmaril.Prelude.ABI.Placement.Thms

/-! # Validated layouts, typed profiles and ordered placement -/

public section
namespace Silmaril

universe u v
variable {A : Type v} {α : Type u}

@[simp] theorem Layout.ofSizeAlign_self (l : Layout) :
    Layout.ofSizeAlign l.size l.alignment = l := rfl

@[simp] theorem Layout.ofPair_toPair (l : Layout) : ofPair l.toPair = .ok l := by
  simp [ofPair, OffsetSet.Placement.Field.ofPair?, OffsetSet.Placement.Field.toPair, l.positive]

theorem Layout.ofPair_error (p : Nat × Nat) :
    ofPair p = .error .invalidAlignment ↔ p.2 = 0 := by
  by_cases h : 0 < p.2 <;> simp [ofPair, OffsetSet.Placement.Field.ofPair?, h] <;> omega

/-- Projecting to raw pairs and validating loses no layout or list position. -/
@[simp] theorem Layout.fields?_toPairs (ls : List Layout) :
    OffsetSet.Placement.fields? (ls.map OffsetSet.Placement.Field.toPair) = some ls :=
  (OffsetSet.Placement.fields?_eq_some _ _).2 rfl

/-- The C bridge is selected here because only a C type and a scalar table are in scope. -/
theorem layoutIn_hasType {P : Type} (p : P) (T : Type) [CLayout.HasType T]
    [ABI.Aligned p ScalarABI.CScalar] :
    layoutIn p T = (CLayout.HasType.ty T).field p := rfl

theorem layoutOf_default [HasLayoutIn ScalarABI.Target.x86_64SysV α] :
    layoutOf α = layoutIn ScalarABI.Target.x86_64SysV α := rfl

namespace ABI

@[simp] theorem field_apply (f : α → Layout) (i : α) : field f i = f i := rfl

theorem layouts_eq_fields (abi : A) [Aligned abi α] (ids : List α) :
    layouts abi ids = (natural abi ids).fields :=
  (Plan.fields_ofFn (field abi) ids).symm

/-- The partial interface restricted to a total profile cannot fail. -/
theorem lookupLayouts_total (abi : A) [Aligned abi α] (ids : List α) :
    lookupLayouts abi ids = .ok (layouts abi ids) :=
  List.mapM_pure (m := Except Layout.Error) (f := field abi) (l := ids)

end ABI
end Silmaril
