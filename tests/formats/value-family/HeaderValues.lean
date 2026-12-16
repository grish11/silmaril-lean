module

import Silmaril.Prelude.ValueFamily.CStruct.Thms
import Silmaril.Prelude.ValueFamily.Layout
import Silmaril.Formats.Sqlite.File.Header.Reflect.Thms
import ValueFixture

open Silmaril ValueFamily
open Formats.Sqlite.File.Header (Raw)
namespace HeaderValues

inductive Octets
inductive Numbers

instance : Family Octets := ⟨Raw.Field, fun f => Vector UInt8 f.width⟩
instance : Family Numbers := ⟨Raw.Field, fun _ => Nat⟩
instance : Intersection Raw Octets := ⟨fun f h => h.slot f⟩
instance : Intersection Raw Numbers := ⟨fun f h => h.value f⟩

class SourceSpan (F : Type) [Family.{0,0,0} F] where
  span : Tag F → Span

instance : SourceSpan Octets := ⟨Raw.Field.span⟩

theorem pageSize (h : Raw) :
    let t := Raw.Field.pageSize
    SourceSpan.span (F := Octets) t = ⟨16, 2⟩ ∧
    project Octets t h = h.slot .pageSize ∧
    project Numbers t h = h.value .pageSize := by
  fail_if_success have := (inferInstance : SourceSpan Numbers)
  fail_if_success have := (inferInstance : Ordered Numbers)
  fail_if_success have := (inferInstance : Product Raw Numbers)
  exact ⟨rfl, rfl, rfl⟩

instance : Labels Octets := ⟨fun t => some t.label⟩
instance : Ordered Octets :=
  ⟨23, Raw.Field.position, Raw.Field.atPosition, Raw.Field.slots.from_to, Raw.Field.slots.to_from⟩

instance : SlotMap Octets Raw.Field.slots where
  count_eq := rfl
  type_eq t := by
    change _ = Raw.Field.slots.type (Raw.Field.slots.fromFin (Raw.Field.slots.toFin t))
    rw [Raw.Field.slots.from_to]
    rfl
  label_eq t n h := by
    change _ = Raw.Field.slots.name (Raw.Field.slots.fromFin (Raw.Field.slots.toFin t))
    rw [Raw.Field.slots.from_to]
    exact (Option.some.inj h).symm

theorem index (f : Raw.Field) : SlotMap.index Octets Raw.Field.slots f = f :=
  Raw.Field.slots.from_to f

local instance (abi : ScalarABI.Target) : FieldLayouts abi Octets :=
  FieldLayouts.ofProviders abi Octets (Raw.Field.providers abi)

local instance (abi : ScalarABI.Target) : FieldTrees abi Octets ScalarABI.CScalar :=
  FieldTrees.ofProviders abi Octets (Raw.Field.providers abi)

theorem rebind (abi : ScalarABI.Target) :
    Nonempty (CReflect.CTypeLikeIn abi (CStruct abi Octets) ScalarABI.CScalar) ∧
    layoutOf (CStruct abi Octets) = layoutIn abi Raw :=
  ⟨⟨inferInstance⟩, CStruct.layout_ofProviders abi Octets (Raw.Field.providers abi)
    (Raw.Field.group abi) (CReflect.CTypeLikeIn.agrees (abi := abi) (T := Raw)).2⟩

theorem conflict :
    letI : Labels Octets := ⟨fun _ => some "magic"⟩
    ¬ SlotMap Octets Raw.Field.slots := by
  intro h
  have bad : "magic" = "pageSize" := h.label_eq Raw.Field.pageSize _ rfl
  exact (by decide : "magic" ≠ "pageSize") bad

end HeaderValues
