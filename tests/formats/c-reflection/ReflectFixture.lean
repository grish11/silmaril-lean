module

public import Silmaril.Prelude.ByteStruct.Thms
public import Silmaril.Prelude.ByteStruct.Array.Defs
public import Silmaril.Prelude.CUnion.Thms
public import Silmaril.Prelude.CEnum.Thms
public import Silmaril.Prelude.Pointer.Defs
import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.CUnion.Derive
import Silmaril.Prelude.CEnum.Derive

/-! Downstream consumers see the generated instances without importing the generators. -/

@[expose] public section
namespace ReflectFixture
open Silmaril

inductive Handle : Type
abbrev Ref := TypedPtr Handle

@[c_struct layout=ScalarABI.Target.i386SysV]
structure Slot (T : Type) where
  item : T

@[c_enum UInt8 (ready = 41, empty = 7)]
inductive Status where
  | ready (handle : Ref)
  | empty

@[c_union]
inductive Payload where
  | samples (values : Vector UInt32 2)
  | buffer (length : UInt32) (data : Ref)

@[c_struct]
structure Packet where
  tag : Status.Tag
  payload : Payload

end ReflectFixture
