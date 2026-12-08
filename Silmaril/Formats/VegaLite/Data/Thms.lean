module

import Silmaril.Formats.VegaLite.Data.Defs

/-! # VegaLite data layer structural properties -/

namespace Silmaril.Formats.VegaLite.Data

/-- An empty inline dataset has zero rows. -/
theorem InlineData.rowCount_empty : ({ values := [] } : InlineData T).rowCount = 0 := rfl

/-- An empty inline dataset has zero arity. -/
theorem InlineData.arity_empty : ({ values := [] } : InlineData T).arity = 0 := rfl

/-- An empty inline dataset vacuously has consistent arity. -/
theorem InlineData.consistentArity_empty : ({ values := [] } : InlineData T).ConsistentArity := by
  intro _ h; exact absurd h (List.not_mem_nil _)

/-- Looking up a field in its own row succeeds. -/
theorem lookupField_self (field : String) (v : CellValue T) (rest : InlineRow T) :
    lookupField ((field, v) :: rest) field = some v := by
  simp [lookupField, List.find?, BEq.beq]

/-- A URL data source is not inline. -/
theorem DataSource.url_ne_inline (u : UrlData) (d : InlineData T) :
    DataSource.url u ≠ DataSource.inline d := by
  intro h; cases h

end Silmaril.Formats.VegaLite.Data
