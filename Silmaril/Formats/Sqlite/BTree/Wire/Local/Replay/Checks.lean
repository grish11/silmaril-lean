module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay.Defs

namespace Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay.Checks

def auto : Bytes := ⟨include_bytes "../../../../Integrity/Ownership/data/ptrmap.db"⟩

-- Compare the two coverage conditions using the actual forest claims.
def inspect (root n : Nat) : Option (Bool × Bool × Bool) := do
  let s ← (Integrity.WholeImage.read auto).toOption
  let e ← Rooted.imageEvidence? s.free.image n
  let claimed := decide (Integrity.Ownership.Claim.mk n (.tree root) ∈ s.claims.entries)
  return (claimed, Integrity.WholeImage.pageCovered s.free.image root e,
    e.header.cellCount != 0 || n == root)

#guard inspect 4 4 == some (true, true, true)
#guard inspect 4 6 == some (true, true, true)
#guard inspect 3 6 == some (false, true, true)
-- Stale bytes on a freelist leaf can pass full annotation replay and coverage.
#guard inspect 3 23 == some (false, true, true)

def schema : Bytes := ⟨include_bytes "../../../../Integrity/Interior/data/schema-interior.db"⟩

def emptyRoot : Option (Nat × Bool × Bool) := do
  let i ← File.parse? schema
  let e ← Rooted.imageEvidence? i 2
  return (e.header.cellCount, Integrity.WholeImage.pageCovered i 2 e,
    Integrity.WholeImage.pageCovered i 1 e)

#guard emptyRoot == some (0, true, false)

end Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay.Checks
