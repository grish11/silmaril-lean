module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Wire.Local.Space.Thms
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.BTree.Wire.Local.Space.Thms

namespace Silmaril.Formats.Sqlite.BTree.Wire.Local.Space.Checks

def ordinary : Bytes := ⟨include_bytes "../../../../Integrity/Interior/data/table-index.db"⟩
def fragments : Bytes := ⟨include_bytes "../../../Rowid/data/rowid-fragments.db"⟩
def first : Bytes := ⟨include_bytes "../../../Rowid/data/rowid-first-block.db"⟩

def inspect (db : Bytes) (n : Nat) : Option (Bool × List (Nat × Nat)) := do
  let p ← readImage? (← File.parse? db) n
  return (decide p.DocumentedSpace, p.fragmentSpans.map (fun s => (s.start, s.stop)))

-- All four kinds occur on these pages.
#guard [1, 2, 3, 4, 6].all fun n => (inspect ordinary n).map Prod.fst == some true

#guard inspect first 9 == some (true, [(158, 160)])

-- Unmodified stock SQLite pages admitted by the aggregate space check.
-- One has a four-byte gap. The other has no cell before the first freeblock.
#guard inspect fragments 4 == some (false, [(162, 166), (315, 316)])
#guard inspect first 3 == some (false, [(149, 152)])

end Silmaril.Formats.Sqlite.BTree.Wire.Local.Space.Checks
