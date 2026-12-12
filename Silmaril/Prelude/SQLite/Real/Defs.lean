module

public import Init.Data.Float.Model.Float

/-! # Binary64 storage shared by the prelude and relational SQLite models -/

@[expose] public section

namespace Silmaril.SQLite.Relational

/-- IEEE binary64 bits, excluding NaNs. Equality distinguishes signed zeros and admits both
infinities. This is representation equality, separate from SQL equality. -/
structure Real where
  bits : UInt64
  notNaN : (Float.Model.ofBits bits).isNaN = false
  deriving DecidableEq, Repr

/-- Reject every NaN bit pattern and retain the original bits otherwise. -/
def Real.ofBits (bits : UInt64) : Option Real :=
  if h : (Float.Model.ofBits bits).isNaN = false then some ⟨bits, h⟩ else none

end Silmaril.SQLite.Relational
