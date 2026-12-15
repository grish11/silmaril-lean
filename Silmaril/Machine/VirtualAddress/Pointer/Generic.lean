module

public import Silmaril.Prelude.ByteStruct.Derive
public import Silmaril.Machine.VirtualAddress.Pointer.Representation
meta import Silmaril.Prelude.ByteStruct.Derive
meta import Silmaril.Machine.VirtualAddress.Pointer.Representation

/-! Generic C fields need width evidence at the selected ABI. -/

@[expose] public section
namespace Silmaril.Machine.VirtualAddress.Examples

open ScalarABI

@[c_struct packed]
structure Envelope (T : Type) where
  item : T

#guard (Envelope.byteLayout (T := UInt64)).width == 8
#guard (Envelope.byteLayout (T := Char)).width == 4
#guard (Envelope.byteLayout (T := NonZero Int16)).width == 2
#guard (Envelope.byteLayout (T := VPtr48)).width == 8
#guard (Envelope.byteLayout (T := NonNull VPtr48?)).width == 8

@[c_struct layout=Target.i386SysV]
structure Tagged (T : Type) where
  tag : UInt8
  item : T

#guard (Tagged.byteLayout (T := VPtr48)).width == 12
#guard (Tagged.byteLayout (T := Char)).width == 8

example {A : Type} (abi : A) [ABI.Aligned abi CScalar] [ByteStruct.CWidth abi UInt32] :
    ByteStruct.CWidth abi Char := inferInstance

example {A : Type} (abi : A) [ABI.Aligned abi CScalar] [ByteStruct.CWidth abi UInt64] :
    ByteStruct.CWidth abi (NonNull VPtr48?) := inferInstance

-- A profile may have geometry without a compatible byte encoding.
private def narrow : ABI.LayoutFn CScalar := ⟨fun _ => (1, 1), fun _ => Nat.zero_lt_one⟩

example : ¬ByteStruct.CWidth narrow Char := by
  fail_if_success have : ByteStruct.CWidth narrow Char := inferInstance
  exact fun h => (by decide : 4 ≠ 1) h.width_eq

example : ¬ByteStruct.CWidth narrow VPtr48 := by
  fail_if_success have : ByteStruct.CWidth narrow VPtr48 := inferInstance
  exact fun h => (by decide : 8 ≠ 1) h.width_eq

end Silmaril.Machine.VirtualAddress.Examples
