module

public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.ByteStruct.Derive
public import Silmaril.Prelude.ByteStruct.PrivateImport
import Silmaril.Prelude.LayoutTree.Traversal.Defs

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

@[c_struct packed]
structure Prefix (n : Nat) where
  magic : Blob.FixedBytes n
  flags : UInt16

example (n : Nat) : (Prefix.byteLayout (n := n)).width = (Prefix.defaultLayout (n := n)).size :=
  Prefix.width_eq

@[c_struct]
structure Batch where
  items : Vector PrivateImport.Entry 2
  empty : Vector UInt64 0

example : (layoutOf Batch).toPair = (8, 8) := by decide +kernel
example : ((treeOf Batch).leafAt? [0, 1, 0]).map (·.path) =
    some [.member .struct false 0, .name "items", .element 1, .member .struct false 0, .name "tag"] :=
  by decide +kernel
example : Batch.byteLayout.width = 8 := by decide +kernel

example (n : Nat) (abi : ScalarABI.Target) : CWidth abi (Vector UInt16 n) := inferInstance

end Silmaril.ByteStruct.Reflection.Examples
