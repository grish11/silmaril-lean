module

import ReflectFixture
import Silmaril.Prelude.PointerMeta.Shape
import Silmaril.Prelude.PointerMeta.Pointer
import Silmaril.Prelude.PointerMeta.Storage
import Silmaril.Prelude.CReflect.Typed
import Silmaril.Prelude.Pointer.Representation
import Silmaril.Prelude.LayoutTree.Normal.Family

open Silmaril ReflectFixture
open ScalarABI (Target)
namespace ReflectImports

theorem item {T : Type} (x : Slot T) :
    (Slot.reflectedFields Slot.field.item).get x = x.item := rfl

theorem arms (x : Payload) :
    Payload.reflectedArms.Fields 1 = (UInt32 × Ref) ∧
    Payload.reflectedArms.put (Payload.variant x) (Payload.reflectedArms.get x) = x :=
  ⟨rfl, Payload.reflectedArms.put_get x⟩

theorem profiles :
    (layoutOf Packet).toPair = (24, 8) ∧
    (layoutIn Target.i386SysV Packet).toPair = (12, 4) := by decide +kernel

theorem alternatives (i : (dnfOf Packet).alternatives.Index) :
    (UnionLike.arm (dnfOf Packet) i).layout = layoutOf Packet := by
  fail_if_success have := conjOf Packet
  exact dnfOf_layout Packet

theorem pointer :
    PointerDefault Ref ∧ PointerIn Target.win64 Ref ∧
    PointerIn Target.i386SysV (TypedPtr Handle UInt32) ∧
    PointerDecl.target? (NonNull Ref) = some Handle ∧
    PointerDecl.nullable? (NonNull Ref) = some false ∧
    PointerDecl.nullable? Ref = some true :=
  ⟨inferInstance, inferInstance, inferInstance, rfl, rfl, rfl⟩

theorem sameSize :
    layoutOf Ref = layoutOf UInt64 ∧
    ¬ (CReflect.Provider.default (T := UInt64)).matches (treeOf Ref) := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

theorem mismatch : ¬ PointerIn Target.i386SysV Ref := by
  fail_if_success have := layoutOf Handle
  fail_if_success have := (inferInstance : PointerIn Target.i386SysV Ref)
  intro h
  have bad : 8 = 4 := h.width_eq
  contradiction

theorem bytes : ByteStruct.CWidth Target.x86_64SysV Ref := by
  fail_if_success have := (inferInstance : ByteStruct.CWidth Target.i386SysV Ref)
  fail_if_success have := layoutRepIn Target.i386SysV Ref
  infer_instance

theorem arrays :
    pointerInfo (NonNull Ref) = .direct ∧
    pointerInfo (Vector Ref 2) = .indirect ∧
    PointerFree (Vector Ref 0) ∧
    pointerInfo (Vector Handle 1) = .unknown ∧
    pointerInfo (Handle × Ref) = .indirect :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem unknown :
    @pointerInfo Handle PointerMeta.Child.evidence = .unknown ∧
    ¬ PointerMeta.Info.direct.Refines .free := by
  fail_if_success have := pointerInfo Handle
  exact ⟨rfl, by simp [PointerMeta.Info.Refines]⟩

theorem erased (p : Ref) :
    (CEnum.variant (Status.ready p)).val = 0 ∧
    CEnum.codeAt Status 0 = (41 : UInt8) ∧
    CEnum.index? Status (0 : UInt8) = none := by
  fail_if_success have := layoutOf Status
  exact ⟨rfl, rfl, rfl⟩

end ReflectImports
