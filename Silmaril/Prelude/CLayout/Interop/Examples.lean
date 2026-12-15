module

import Silmaril.Prelude.CLayout.Examples
import Silmaril.Prelude.StructLayout.Defs
import Silmaril.Prelude.CLayout.Interop.Thms

namespace Silmaril.CLayout.Examples

private def p : Target.ScalarProfile .clang := Target.ABIFamily.resolve Target.clang64

example : (envelope false).layout p = (envelope false).defaultLayout :=
  (envelope false).target_layout p

example (r : Record ScalarABI.CScalar 3) :
    (r.layout p).fields = (if r.packed then ABI.dense p (List.ofFn r.members)
      else ABI.natural p (List.ofFn r.members)).fields := r.plan_fields p

example : (RustLayout.ofABI? p.source.scalar p payload.ty).map (·.toField.toPair) =
    some (16, 8) := by decide +kernel

example : RustLayout.ofABI? .i386SysV ScalarABI.Target.i386SysV
    (Ty.array inner.ty (2 ^ 28)) = none := by decide +kernel

-- Fixed codec widths and effective alignments agree, even with packed tail padding disabled.
example {S : Type} {n : Nat} (bytes : StructLayout.Static S) (r : Record ScalarABI.CScalar n)
    (h : r.kind = .struct) (e : (r.layout p).fields = bytes.plan.fields)
    (pad : bytes.tailPad = true ∨ r.packed = true) :
    (r.layout p).size = bytes.width :=
  (r.layout p).plan_width bytes.plan bytes.tailPad h e (pad.imp_right (r.packed_alignment p))

-- Synthetic override of one leaf. Nested type and plan instances must use it too.
local instance : ABI.Aligned p ScalarABI.CScalar :=
  ScalarABI.Storage.aligned p fun i => if i = .long then .four else p.source.scalar.c i

example : ABI.layout p ScalarABI.CScalar.long = (4, 4) := rfl
example : ABI.layout p ScalarABI.CScalar.pointer = (8, 8) := rfl
example : ABI.layout p inner.ty = (8, 4) := by decide +kernel
example : summary ((envelope false).layout p) = (48, 8, [0, 8, 24, 40]) := by decide +kernel
example : ((envelope false).layout p).fields = (ABI.natural p (List.ofFn (envelope false).members)).fields :=
  (envelope false).plan_fields p

end Silmaril.CLayout.Examples
