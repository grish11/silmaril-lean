module

import Silmaril.Prelude.LibC.Thms
import Silmaril.Prelude.ByteStruct.Derive

/-! # Geometry queries without codecs -/

namespace Silmaril.LibC

open ScalarABI (CScalar Target)

example : (layoutOf TimeT).toPair = (8, 8) := rfl
example : (layoutOf PidT).toPair = (4, 4) := rfl
example : (layoutOf Timespec).toPair = (16, 8) := by decide +kernel
example : (layoutOf Itimerval).toPair = (32, 8) := by decide +kernel
example : (treeOf Iovec).layout.toPair = (16, 8) := by decide +kernel
example : (layoutOf Pollfd).toPair = (8, 4) := by decide +kernel
example : Pollfd.record.defaultLayout.offset 2 = 6 := by decide +kernel
example : (layoutOf Sigval).toPair = (8, 8) := by decide +kernel

-- A timer's it_value.tv_nsec and the length of the second scatter/gather buffer.
example : Itimerspec.record.defaultLayout.offset 1 + Timespec.record.defaultLayout.offset 1 =
    24 := by decide +kernel
example : (layoutOf Iovec).size + Iovec.record.defaultLayout.offset 1 = 24 := by decide +kernel

-- A tagged request carrying two scatter/gather buffers and a notification value.
private def request (packed : Bool) : CLayout.Record CScalar 3 where
  packed := packed
  members i := match i.val with
    | 0 => .leaf .char
    | 1 => .array (CLayout.HasType.ty Iovec) 2
    | _ => CLayout.HasType.ty Sigval

example : (request false).defaultLayout.field.toPair = (48, 8) := by decide +kernel
example : (request true).defaultLayout.field.toPair = (41, 1) := by decide +kernel
example : (request true).defaultLayout.offset 1 + (layoutOf Iovec).size +
    Iovec.record.defaultLayout.offset 1 = 25 := by decide +kernel

-- Derive a named record with codec-free libc members.
@[c_struct]
structure Notification where
  fd : Int32
  timer : Itimerspec
  value : Sigval

example : (layoutOf Notification).toPair = (48, 8) := by decide +kernel
example : (treeIn Target.i386SysV Notification).layout.toPair = (24, 4) := by
  decide +kernel

-- Vary the scalar profile while keeping the declarations fixed.
example : (layoutIn Target.i386SysV Timespec).toPair = (8, 4) := by decide +kernel
example : (treeIn Target.i386SysV Iovec).layout.size = 8 := by decide +kernel
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    (treeIn abi Sigval).layout = (Sigval.record.layout abi).field :=
  HasLayoutTreeIn.layout_eq (abi := abi) (T := Sigval)

example : partialLayoutOf FILE = .error .opaque := rfl
example : LookupLayoutTree.tree? FILE = none := rfl
example : LookupLayoutTreeIn.tree? Target.x86_64SysV FILE = none := rfl
example : partialLayoutOf FilePtr = .ok (layoutOf FilePtr) := rfl
example : (treeOf FilePtr).layout.toPair = (8, 8) := rfl
example : (layoutIn Target.i386SysV FilePtr).toPair = (4, 4) := rfl
example : True := by
  fail_if_success have : HasLayout FILE := inferInstance
  fail_if_success have : HasLayoutIn Target.x86_64SysV FILE := inferInstance
  fail_if_success have : CLayout.HasType FILE := inferInstance
  trivial

end Silmaril.LibC
