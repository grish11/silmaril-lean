module

public import Silmaril.Prelude.ByteStruct.Thms
public import Silmaril.Prelude.CEnum.Thms
public import Silmaril.Prelude.CUnion.Bridge.Thms
public import Silmaril.Prelude.LibC.Defs
import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.CEnum.Derive
import Silmaril.Prelude.CUnion.Bridge.Derive

/-! Export the generated declarations while keeping the generators private. -/

@[expose] public section
namespace LayoutFixture
open Silmaril

@[c_enum UInt8 (ok = 0, error = 1)]
inductive Status where | ok | error

@[c_union layout = ScalarABI.Target.i386SysV, c_union_bridge]
inductive Reply where
  | status (code : Status)
  | stream (file : LibC.FilePtr)

@[c_struct layout=ScalarABI.Target.i386SysV]
structure Header where
  status : Status
  time : LibC.Timespec

@[c_struct]
structure Message where
  header : Header
  reply : Reply

end LayoutFixture
