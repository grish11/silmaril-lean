module

public import Init.Data.UInt.Basic

/-! # Concrete bytes -/

namespace Silmaril.Prelude

/-- A concrete unsigned byte. Prefer `UInt8` directly or use this qualified
name when it makes the role of a value clearer. -/
public abbrev Byte := UInt8

end Silmaril.Prelude
