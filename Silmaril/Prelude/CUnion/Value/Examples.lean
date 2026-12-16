module

public import Silmaril.Prelude.CUnion.Examples
import Silmaril.Prelude.CUnion.Derive

/-! Semantic alternatives of the inductive, independent of the C discriminator. -/

@[expose] public section
namespace Silmaril.CUnion.Value.Examples
open CUnion.Examples ValueFamily CReflect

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

abbrev F := Cell.VariantFamily

example : El F Cell.VariantTag.bytes = (UInt32 × CUnion.Examples.Pointer) := rfl
example : label? F Cell.VariantTag.bytes = some "bytes" := rfl
example : position? F Cell.VariantTag.bytes = some 1 := rfl
example : SlotMap F (shapeOf Cell).variants := inferInstance
example (t : Tag F) : SlotMap.index F (shapeOf Cell).variants t = Cell.variantIndex t := rfl
example (x : Cell) : Cell.variantIndex (getTag F x) = Cell.variant x := rfl
example (x : Number) : CheckTag.check (F := F) (t := Cell.VariantTag.bytes) (Cell.numeric x) = false := rfl
example (x : Number) : KnownArm.recover? (F := F) Cell.VariantTag.bytes (Cell.numeric x) = none := rfl
example : InjectVariantFrom Cell F Cell.VariantTag.bytes (UInt32 × CUnion.Examples.Pointer) :=
  inferInstanceAs (InjectVariant Cell F Cell.VariantTag.bytes)
example (n : UInt32) (p : CUnion.Examples.Pointer) :
    (inject F Cell.VariantTag.bytes (n, p) : Cell) = Cell.bytes n p := rfl

theorem split_join (s : Payload F) : unpack F (pack F s : Cell) = s :=
  LawfulVariant.unpack_pack s

theorem join_split (x : Cell) : pack F (unpack F x) = x :=
  Coproduct.inject_unpack x

example : El Event.VariantFamily Event.VariantTag.endOfStream = Unit := rfl
example : (inject Event.VariantFamily Event.VariantTag.endOfStream () : Event) = .endOfStream := rfl
example : El Binders.VariantFamily Binders.VariantTag.repeated = (UInt8 × UInt16 × UInt8 × UInt32) := rfl

@[c_union tags = Arm layout = ScalarABI.Target.i386SysV]
private inductive Result where
  | mk (n : UInt32)
  | VariantTag (n : UInt32)
  | done

example : Result.variantIndex Result.Arm.mk = 0 := rfl
example : Result.variantIndex .VariantTag = 1 := rfl

example (n : UInt32) :
    KnownArm.recover? (F := Result.VariantFamily) Result.Arm.mk (Result.VariantTag n) = none := rfl

abbrev Callback := CLayout.Ranked .pointer (UInt32 → UInt32)

@[c_union]
inductive Handler where
  | before (f : Callback)
  | after (f : Callback)

example : True := by
  fail_if_success have : DecidableEq Callback := inferInstance
  trivial

theorem recover_callback (t : Handler.VariantTag) (f : El Handler.VariantFamily t) :
    KnownArm.recover? (F := Handler.VariantFamily) t
      (inject Handler.VariantFamily t f : Handler) = some f :=
  KnownArm.recover_inject (T := Handler) (F := Handler.VariantFamily) t f

end Silmaril.CUnion.Value.Examples
