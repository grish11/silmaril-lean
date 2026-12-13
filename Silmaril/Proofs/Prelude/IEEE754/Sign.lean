module

public import Init.Data.Float.Float
import Silmaril.Prelude.IEEE754.Bits64.Thms

/-! # Sign independence of binary64 NaN classification -/

public section

namespace Silmaril.Proofs.Prelude.IEEE754

theorem signFlip (a : UInt64) :
    (Float.Model.ofBits (a ^^^ 0x8000000000000000)).isNaN =
    (Float.Model.ofBits a).isNaN := by
  rw [Silmaril.IEEE754.Bits64.model_nan_fields, Silmaril.IEEE754.Bits64.model_nan_fields]
  simp [BitVec.extractLsb'_xor]

end Silmaril.Proofs.Prelude.IEEE754
