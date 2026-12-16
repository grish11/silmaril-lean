module

public import Silmaril.Prelude.LibC.Reflection.Defs
public import Silmaril.Prelude.LibC.Linux.Thms
public import Silmaril.Prelude.CReflect.Projection
public import Silmaril.Prelude.PointerMeta.Full

public section
namespace Silmaril.LibC

open ScalarABI (CScalar)
open CReflect

theorem filePtr_target : PointerDecl.target? FilePtr = some FILE := rfl

theorem Timespec.pointerFree : PointerFree Timespec := by decide +kernel

theorem Iovec.pointerFields : (PointerMeta.fields Iovec (0 : Fin 1)).direct.map Fin.val = [0] := by
  decide +kernel

theorem Sigval.armKinds :
    (PointerMeta.fields Sigval (0 : Fin 2)).direct.map Fin.val = [] ∧
    (PointerMeta.fields Sigval (1 : Fin 2)).direct.map Fin.val = [0] := by decide +kernel

theorem Msghdr.iovType : (StructLike.fields Msghdr).type Msghdr.field.msg_iov = TypedPtr Iovec :=
  rfl

theorem Msghdr.pointerFields :
    (PointerMeta.fields Msghdr (0 : Fin 1)).direct.map Fin.val = [0, 2, 4] := by decide +kernel

theorem Mmsghdr.indirectFields :
    (PointerMeta.fields Mmsghdr (0 : Fin 1)).indirect.map Fin.val = [0] := by decide +kernel

theorem Linux.FutexWaitv.pointerFree : PointerFree Linux.FutexWaitv := inferInstance

end Silmaril.LibC
