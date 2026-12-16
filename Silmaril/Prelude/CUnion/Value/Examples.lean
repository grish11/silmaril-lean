module

public import Silmaril.Prelude.CUnion.Examples
import Silmaril.Prelude.CUnion.Derive

/-! Semantic alternatives of the inductive, independent of the C discriminator. -/

@[expose] public section
namespace Silmaril.CUnion.Value.Examples
open CUnion.Examples

example (t : Cell.VariantTag) : Cell.variantAt (Cell.variantIndex t) = t := rfl
example (i : Fin 2) : Cell.variantIndex (Cell.variantAt i) = i := rfl
example : Cell.variantIndex .bytes = 1 := rfl
example : Cell.tagValue (Cell.variantIndex .bytes) = 7 := rfl
example : Qualified.Message.variantIndex Qualified.Message.VariantTag.a.b = 0 := rfl
example : Qualified.Message.variantIndex Qualified.Message.VariantTag.c.b = 1 := rfl
example : Qualified.Message.variantIndex .«a.b» = 2 := rfl
example : True := by
  fail_if_success have : Number.VariantTag := Cell.VariantTag.bytes
  trivial

@[c_union tags = Arm layout = ScalarABI.Target.i386SysV]
private inductive Result where
  | mk (n : UInt32)
  | VariantTag (n : UInt32)
  | done

example : Result.variantIndex Result.Arm.mk = 0 := rfl
example : Result.variantIndex .VariantTag = 1 := rfl

end Silmaril.CUnion.Value.Examples
