module

public import Silmaril.Prelude.PointerMeta.Full
public import Silmaril.Prelude.PointerMeta.Paths

/-! # Automatic proofs and rejected declarations -/

@[expose] public section
namespace Silmaril.PointerMeta.Examples

open CReflect ScalarABI

structure Opaque where
  id : Nat

structure Callback where

instance : PointerDecl Callback := ⟨none, none⟩

example : pointerInfo Callback = .direct := rfl
example : pointerInfo (TypedPtr (TypedPtr Opaque)) = .direct := rfl
example : pointerInfo (Vector Callback 5) = .indirect := rfl
example : PointerFree (Vector Callback 0) := inferInstance
example : PointerFree (Vector Opaque 0) := inferInstance
example : pointerInfo (Vector Opaque 1) = .unknown := rfl
example : pointerInfo (Callback × Opaque) = .indirect := by decide +kernel

/-- The table captures the selected child evidence at instance search time. -/
structure Cell (U : Type) where
  value : U

instance (U : Type) : StructLike (Cell U) := ⟨.single "value" U⟩
instance (U : Type) [c : Child U] : Children (Cell U) :=
  ⟨fun _ _ => c.evidence, .payloads⟩

example : PointerFree (Cell (Cell UInt32)) := inferInstance
example : PointerFree (Cell (Cell UInt32)) := pointerFree _
example : pointerInfo (Cell Opaque) = .unknown := by decide +kernel
example : (pointerFree? (Cell Opaque)).isNone := by decide +kernel
example : True := by
  fail_if_success have _ : PointerFree (Cell Opaque) := inferInstance
  fail_if_success have _ : HasPointerInfo Opaque := inferInstance
  trivial

instance (U : Type) [CLayout.HasType U] : CLayout.HasType (Cell U) :=
  ⟨.record .struct false 1 fun _ => CLayout.HasType.ty U⟩

section Profiles

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]
variable (U : Type) [CLayout.HasType U]

instance : HasBindingIn abi (Cell U) CScalar where
  binding := .record ⟨false, fun _ => treeIn abi U, rfl,
    fun _ => by
      change nameFits "value" (LayoutTree.resolve abi (CLayout.HasType.ty U))
      cases CLayout.HasType.ty U <;> trivial⟩

instance : CTypeLikeIn abi (Cell U) CScalar where
  providers := fun _ => .explicit abi
  agrees := ⟨rfl, fun _ => by
    change unlabel (child (LayoutTree.resolve abi (CLayout.HasType.ty U))) =
      unlabel (LayoutTree.resolve abi (CLayout.HasType.ty U))
    cases CLayout.HasType.ty U <;> rfl⟩

instance : HasBinding (Cell U) CScalar := HasBindingIn.select Target.x86_64SysV _ rfl
instance : CTypeLike (Cell U) CScalar := CTypeLikeIn.select Target.x86_64SysV _ rfl

example : Full (Cell UInt32) CScalar := inferInstance
example : FullIn abi (Cell (Cell (TypedPtr Opaque))) CScalar := inferInstance

end Profiles

/-- One pointer arm and one by-value, single-pointer record arm. -/
inductive Choice where
  | callback (p : Callback)
  | cell (r : Cell Callback)

abbrev arg (v : Fin 2) := if v = 0 then Callback else Cell Callback

instance : HasShape Choice := ⟨.union (.ofFin 2 ["callback", "cell"].get arg)
  fun v => .single "arg" (arg v)⟩

instance : Children Choice where
  child v _ := by
    change HasPointerInfo (arg v)
    unfold arg
    split <;> infer_instance
  policy := .payloads

example : (directPaths Choice).map (Path.ordinal Choice) = [(0, 0)] := by decide +kernel
example : (indirectPaths Choice).map (Path.ordinal Choice) = [(1, 0)] := by decide +kernel
example : (eitherPaths Choice).map (Path.ordinal Choice) = [(0, 0), (1, 0)] := by decide +kernel
example : (eitherPaths Choice).Nodup := paths_nodup Choice _
example : pointerInfo Choice = .indirect := by decide +kernel

-- The same source fields need not occupy any storage in a tag-only representation.
section Erasure

local instance : Children Choice := { (inferInstance : Children Choice) with
  policy := .tagOnly .free }

example : eitherPaths Choice = [] := rfl
example : PointerFree Choice := inferInstance

end Erasure

section Override

local instance : Overrides (Cell Opaque) := ⟨fun _ _ => .direct, fun _ _ => .inl rfl⟩

example : pointerInfo (Cell Opaque) = .indirect := by decide +kernel
example : ¬Info.Refines .direct .free := by simp [Info.Refines]

end Override

section Conflict

-- Matching the number of fields cannot hide a discrepancy with the chosen provider.
local instance : Children (Cell UInt32) := ⟨fun _ _ => ⟨.direct⟩, .payloads⟩

example : True := by
  fail_if_success have _ : Full (Cell UInt32) CScalar := inferInstance
  trivial

example : ¬Full (Cell UInt32) CScalar := by decide +kernel

end Conflict

section WrongPolicy

local instance : Children (Cell UInt32) := ⟨fun _ _ => ⟨.free⟩, .tagOnly .free⟩

example : PointerFree (Cell UInt32) := inferInstance
example : ¬Full (Cell UInt32) CScalar := by decide +kernel

end WrongPolicy

end Silmaril.PointerMeta.Examples
