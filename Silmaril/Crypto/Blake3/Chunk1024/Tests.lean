module

import Silmaril.Crypto.Blake3.Chunk1024.Thms

/-! Kernel-checked examples for `compress1024` (`decide +kernel`). Byte `i` of `pattern` is
`i % 251`, the official BLAKE3 test pattern. -/

namespace Silmaril.Crypto.Blake3.Chunk1024.Tests

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Chunk1024

def pattern : Nat := KBytes.leVal ((List.range 1024).map fun i => UInt8.ofNat (i % 251))

/-- Singleton ROOT: the official 1024-byte digest `42214739f095a406…`, read little-endian. -/
example : compress1024 true 0 pattern =
    111881208524973610802214738455996712697215643049112372884268304962471508517186 := by
  decide +kernel

/-- Chunk chaining value, counter 5 (Python reference). -/
example : compress1024 false 5 pattern =
    84714615463617020365847264930757355637450588826405990524971109122228579958839 := by
  decide +kernel

/-- A counter above `2^32` (both counter words in use), against the library path. -/
example : compress1024 false (2 ^ 40 + 7) pattern = Swar.chunkOutputNat false (2 ^ 40 + 7) 1024 pattern := by
  decide +kernel

/-- The ROOT output differs from the chaining value of the same chunk. -/
example : compress1024 true 0 pattern ≠ compress1024 false 0 pattern := by decide +kernel

end Silmaril.Crypto.Blake3.Chunk1024.Tests
