module

public import Silmaril.Prelude.SQLite.Real.Defs

/-! # Binary64 representation equality -/

public section

namespace Silmaril.SQLite.Relational

namespace Real

@[simp] theorem ofBits_bits (real : Real) : ofBits real.bits = some real := by
  simp [ofBits, show IEEE754.Bits64.isNaN real.bits = false from real.notNaN]

theorem bits_injective : Function.Injective Real.bits := fun ⟨_, _⟩ ⟨_, _⟩ h => by
  cases h
  rfl

end Real

end Silmaril.SQLite.Relational
