module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.BinaryRepeat

/-- Check the signed count and bounded result size before copying raw octets.
No heap cell represents the result. -/
def copy (payload : Array UInt8) (count : Int) : Meaning Value := do
  let copies ← fromExcept (checkedRepeatCount payload.size count)
  pure (.bytes (repeatFields payload.toList copies).toArray)

end Silmaril.Languages.Starlark.Lists.BinaryRepeat
