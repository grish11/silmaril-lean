module

public import Silmaril.Prelude.SQLite.Number.Defs

/-! # Numeric boundary cases in SQLite -/

public section

namespace Silmaril.SQLite.Number

theorem chain_left (a b c : Number) :
    (a + b) * c = lift mul? (add? a b) (some c) := rfl

theorem chain_right (a b c : Number) :
    a * (b + c) = lift mul? (some a) (add? b c) := rfl

theorem neg_zeros : -(real Real.zero) = real Real.zero ∧
    -(real Real.negZero) = real Real.zero := by decide +kernel

theorem div_zeros (x : Number) :
    x / real Real.zero = none ∧ x / real Real.negZero = none := ⟨rfl, rfl⟩

theorem truncation :
    integer (-7) / integer 3 = some (integer (-2)) ∧
    integer (-7) % integer 3 = some (integer (-1)) := by decide +kernel

theorem min_div_neg_one :
    integer Int64.minValue / integer (-1) = some (-(integer Int64.minValue)) := by
  decide +kernel

theorem infinity_times_zero : real Real.infinity * integer 0 = none := by decide +kernel

end Silmaril.SQLite.Number
