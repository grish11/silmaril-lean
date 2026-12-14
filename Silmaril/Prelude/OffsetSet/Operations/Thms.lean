module

public import Silmaril.Prelude.OffsetSet.Operations.Shift.Thms
public import Silmaril.Prelude.OffsetSet.Operations.Overlay.Thms
public import Silmaril.Prelude.OffsetSet.Operations.Gaps.Thms

/-! Operations on existing offset sets and their finite normal forms. -/

public section

namespace Silmaril.OffsetSet.Operations

variable {α β : Type*} [HasOffsets α] [HasOffsets β] (d : Nat) (x : α) (y : β)

theorem shift_union : shift d (union x y) = union (shift d x) (shift d y) :=
  Set.image_union (shiftSpan d) _ _

theorem shift_inter : shift d (inter x y) = inter (shift d x) (shift d y) :=
  Set.image_inter (shiftSpan_injective d)

end Silmaril.OffsetSet.Operations
