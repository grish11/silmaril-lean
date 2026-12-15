module

public import Silmaril.Prelude.LibC.Defs
import Silmaril.Prelude.CLayout.Thms

/-! # Geometry of the selected libc declarations -/

public section
namespace Silmaril.LibC

variable {A : Type} (abi : A)

@[simp] theorem file_opaque : partialLayoutIn abi FILE = .error .opaque := rfl

variable [ABI.Aligned abi ScalarABI.CScalar]

theorem filePtr_layout : layoutIn abi FilePtr = ABI.field abi ScalarABI.CScalar.pointer := rfl

/-- Equal geometry under the selected typedefs. The subsecond units still differ. -/
theorem time_layout : layoutIn abi Timespec = layoutIn abi Timeval := rfl

theorem sigval_overlap (arm : Fin 2) : (Sigval.record.layout abi).offset arm = 0 :=
  CLayout.Layout.union_offset _ arm rfl

end Silmaril.LibC
