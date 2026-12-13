module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Wire.Roles.Snapshot
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.BTree.Wire.Roles.Snapshot

/-! Stock SQLite images with incremental auto-vacuum, stale freelist
bytes and multi-page overflow. -/

namespace Silmaril.Formats.Sqlite.BTree.Wire.Roles.Checks

def auto : Bytes := ⟨include_bytes "../../../Integrity/Ownership/data/ptrmap.db"⟩
def spill : Bytes := ⟨include_bytes "../../../Integrity/Overflow/data/overflow-table.db"⟩

def classes : Bool :=
  match Integrity.WholeImage.read auto with
  | .error _ => false
  | .ok s =>
    let atPage := fun n r => decide (RoleAt (.ofImage s.free.image) s.claims n r)
    atPage 1 .btree && atPage 2 .pointerMap && atPage 10 .overflow &&
      atPage 18 .freelistTrunk && atPage 23 .freelistLeaf &&
      (readImagePage? s.free.image 23).isSome && !atPage 23 .btree &&
      !atPage 0 .btree && !atPage 33 .pointerMap

#guard classes

def entry (n : Nat) : Option File.PointerEntry := do
  File.pointerEntry? (← File.parse? auto) n

#guard (entry 1).isNone && (entry 2).isNone
#guard entry 3 == some ⟨.root, 0⟩
#guard entry 6 == some ⟨.btreeChild, 4⟩
#guard entry 10 == some ⟨.firstOverflow, 4⟩
#guard entry 23 == some ⟨.free, 0⟩

-- Exercise the lock collision without allocating a gigabyte.
def displaced : Option Bool := do
  let i ← File.parse? auto
  let h := { i.header with pageSize := 1024, reserved := 250 }
  let f : Integrity.Ownership.Frame := ⟨h, 1048600⟩
  let cs : Integrity.Ownership.Claims := ⟨[], [], ⟨[], []⟩⟩
  return decide (RoleAt f cs 1048577 .lockByte) &&
    decide (RoleAt f cs 1048578 .pointerMap) &&
    File.pointerMapPage h 1048579 == 1048578 && slot h 1048579 == 0

#guard displaced == some true

def chain (remaining : Nat) : Option (List Nat × Nat) := do
  let i ← File.parse? spill
  let (pages, chunk) ← Integrity.Overflow.readChain? (.ofBytes i.source)
    (Tree.overflowGeometry i) i.pageCount 9 remaining
  return (pages, chunk.length)

#guard chain 509 == some ([9, 10], 509)
#guard chain 1016 == some ([9, 10], 1016)
#guard (chain 508).isNone && (chain 1017).isNone

end Silmaril.Formats.Sqlite.BTree.Wire.Roles.Checks
