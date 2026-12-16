module

import Silmaril.Prelude.ValueFamily.CUnion.Reflect
import Silmaril.Prelude.ValueFamily.CUnion.Thms
import Silmaril.Prelude.ValueFamily.Layout
import Silmaril.Prelude.CUnion.Examples

/-! Reuse a generated declaration with a two-field arm and a sparse tag. -/

namespace Silmaril.ValueFamily.CUnion.Grouped

open Silmaril.CUnion.Examples (Cell)
open ScalarABI CReflect
private abbrev Addr := Silmaril.CUnion.Examples.Pointer

-- An external family can name the existing arms without changing the source declaration.
private inductive F
private instance : Family F := ⟨Fin 2, Cell.reflectedArms.Fields⟩
private instance : Ordered F := ⟨2, id, id, fun _ => rfl, fun _ => rfl⟩
private instance : Labels F := ⟨fun j => some ((shapeOf Cell).variants.name j)⟩
private instance : SlotMap F (shapeOf Cell).variants :=
  ⟨rfl, fun _ => rfl, fun _ _ h => (Option.some.inj h).symm⟩
private instance : StoredTags F UInt16 := ⟨Cell.tags⟩
private abbrev host := Target.x86_64SysV
private abbrev guest := Target.i386SysV

example : True := by
  fail_if_success have : HasLayoutIn host (UInt32 × Addr) := inferInstance
  fail_if_success have : HasLayout (CUnion host F) := inferInstance
  trivial

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

private abbrev bundle := ArmBundle.of abi F Cell trivial
private instance : ArmLayouts abi F := (bundle abi).layouts
private instance : ArmTrees abi F CScalar := (bundle abi).trees
private abbrev U := CUnion abi F
private abbrev T := TaggedUnion abi F UInt16

example : CTypeLikeIn abi (U abi) CScalar := inferInstance
example : CTypeLike (T abi) CScalar := inferInstance
example : SlotMap F (shapeOf (T abi)).variants := inferInstance
example : (bundle abi).providers.variant (1 : Fin 2) = none := rfl
example : (bindingOf (U abi)).tag? = none := rfl
example (n : UInt32) (p : Addr) :
    (inject F (1 : Fin 2) (n, p) : T abi).code = 7 := rfl
example : (layoutOf (T host)).toPair = (24, 8) := by decide +kernel
example : (layoutOf (T guest)).toPair = (12, 4) := by decide +kernel
example : layoutOf (T host) = layoutOf Cell := by decide +kernel
example : layoutOf (T guest) = layoutIn guest Cell := by decide +kernel
example : ((bindingOf (T host)).field (1 : Fin 2) (1 : Fin 2)).offset = 16 := by decide +kernel
example : ((bindingOf (T guest)).field (1 : Fin 2) (1 : Fin 2)).offset = 8 := by decide +kernel
example : ((SlotMap.variant? F (bindingOf (U host)) (1 : Fin 2)).map (·.offset)) = some 0 :=
  by decide +kernel

-- Outer packing keeps the interior padding before the pointer in the record arm.
private abbrev Dense := TaggedUnion host F UInt16 true
example : (layoutOf Dense).toPair = (18, 1) := by decide +kernel
example : (layoutOf (TaggedUnion host F UInt16 false true)).toPair = (18, 2) := by decide +kernel
example : ((bindingOf Dense).field (1 : Fin 2) (1 : Fin 2)).offset = 10 := by decide +kernel
example : True := by
  fail_if_success have : HasLayoutIn host (UInt32 × Addr) := inferInstance
  trivial

end Silmaril.ValueFamily.CUnion.Grouped
