module

public import Silmaril.Prelude.IEEE754.Defs

/-! # SQLite non-NaN binary64 storage -/

public section

namespace Silmaril.SQLite

export Relational (Real)

namespace Real
export Relational.Real (bits notNaN ofBits toFloat ofFloat? add? sub? mul? div?
  neg zero negZero infinity negInfinity)
end Real

end Silmaril.SQLite
