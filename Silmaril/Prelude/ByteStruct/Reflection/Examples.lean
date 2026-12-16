module

public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.ByteStruct.PrivateImport

/-! Type and projection recovery without a byte provider for the payload. -/

@[expose] public section
namespace Silmaril.ByteStruct.Reflection.Examples

@[c_struct packed]
structure Checked (T : Type) where
  code : UInt8
  nonzero : code ≠ 0
  item : T

example {T : Type} (x : Checked T) :
    (Checked.reflectedFields Checked.field.item).get x = x.item := rfl

example (T : Type) : (Checked.reflectedFields (T := T) Checked.field.code).type = UInt8 := rfl

example : Checked.field.item.val = 1 := rfl
example : (layoutOf (Checked Float)).toPair = (9, 1) := by decide +kernel
#check_failure Checked.field.nonzero
#check_failure Checked.getter.nonzero

@[c_struct]
structure Witness : Type where
  valid : True

example : (layoutOf Witness).size = 0 := rfl

example (x : PrivateImport.Entry) :
    (PrivateImport.Entry.reflectedFields PrivateImport.Entry.field.tag).get x = x.tag := rfl

end Silmaril.ByteStruct.Reflection.Examples
