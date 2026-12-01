module

public import Silmaril.Prelude.Bytes.Literal.Elab

namespace Silmaril.Data.KBytesLiteral.Examples

-- 18 logical bytes in four full blocks and a two-byte tail.
kbytes_literal sample block_size 4 size 18
  chunks [0x04030201, 0x08070605, 0x0c0b0a09, 0x100f0e0d, 0x1211]
  blocks [3, 4] windows [(4, 8), (7, 11), (18, 18)]

end Silmaril.Data.KBytesLiteral.Examples
