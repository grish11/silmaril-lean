module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Wire.Local.Coverage
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.BTree.Wire.Local.Coverage

/-! SQLite fixtures already used by the interior, rowid and ownership suites. -/

namespace Silmaril.Formats.Sqlite.BTree.Wire.Local.Checks
open Silmaril.Formats

def ordinary : Bytes := ⟨include_bytes "../../../Integrity/Interior/data/table-index.db"⟩
def schema : Bytes := ⟨include_bytes "../../../Integrity/Interior/data/schema-interior.db"⟩
def spilled : Bytes := ⟨include_bytes "../../../Integrity/Interior/data/spilled-index.db"⟩
def fragmented : Bytes := ⟨include_bytes "../../Rowid/data/rowid-fragments.db"⟩
def auto : Bytes := ⟨include_bytes "../../../Integrity/Ownership/data/ptrmap.db"⟩

def summary (db : Bytes) (n : Nat) : Option (PageKind × Nat) := do
  let p ← readImage? (← File.parse? db) n
  return (p.classify.1, p.view.pointerArraySpan.start)

#guard summary ordinary 1 == some (.tableLeaf, 108)
#guard summary schema 1 == some (.tableInterior, 112)
#guard summary ordinary 2 == some (.tableInterior, 12)
#guard summary ordinary 3 == some (.indexInterior, 12)
#guard summary ordinary 4 == some (.indexLeaf, 8)
#guard summary ordinary 6 == some (.tableLeaf, 8)
#guard summary spilled 3 == some (.indexInterior, 12)
#guard summary spilled 19 == some (.indexLeaf, 8)

def firstBlock : Option (Nat × Nat) := do
  let p ← readImage? (← File.parse? fragmented) 4
  return ((← p.freeblocks.head?).start, p.view.header.fragmented)

#guard firstBlock == some (211, 5)

-- An otherwise readable empty table leaf at a supplied address.
def empty (size reserve : Nat) : File.View :=
  let u := size - reserve
  let header : Array UInt8 := #[13, 0, 0, 0, 0, UInt8.ofNat (u / 256), UInt8.ofNat u, 0]
  File.View.ofByteArray ⟨header ++ Array.replicate (u - 8) 0 ++ Array.replicate reserve 165⟩

def probe (db : Bytes) (n size reserve : Nat) : Option (Nat × Option UInt8) := do
  let image ← File.parse? db
  let f : Integrity.Ownership.Frame :=
    ⟨{ image.header with pageSize := size, reserved := reserve }, image.pageCount⟩
  let p ← read? f n (empty size reserve)
  return (p.view.header.contentStart, p.view.reservedTail.get? 0)

#guard probe ordinary 2 65536 0 == some (65536, none)
#guard probe ordinary 2 512 32 == some (480, some 165)
#guard (probe ordinary 2 512 33).isNone
#guard (probe ordinary 2 513 0).isNone
#guard (probe ordinary 0 512 0).isNone
#guard (probe ordinary 20 512 0).isNone
#guard (probe auto 2 512 0).isNone

-- Zero the interior right-child link or duplicate the first cell pointer.
-- The wire reader still frames the page, but the local profile rejects it.
def damaged (duplicate : Bool) : Option (Bool × Bool) := do
  let image ← File.parse? ordinary
  let a := (← image.page? 2).materialize.data.data
  let hi ← a[12]?
  let lo ← a[13]?
  let a := if duplicate then
    (a.setIfInBounds 14 hi).setIfInBounds 15 lo
    else a.setIfInBounds 11 0
  let bytes := File.View.ofByteArray ⟨a⟩
  return ((readPage? bytes 512 2).isSome, (read? (.ofImage image) 2 bytes).isSome)

#guard damaged false == some (true, false)
#guard damaged true == some (true, false)

-- Check the coverage bridge's evidence premises on ordinary assembled
-- tables and indexes, including non-local payloads.
def covered (db : Bytes) (root : Nat) : Option Bool := do
  let i ← File.parse? db
  let a ← (Tree.assembleImage i root).toOption
  return a.tree.pagesEvidence.all fun e =>
    match readImage? i e.number with
    | none => false
    | some p => e.kind == p.view.kind && e.header == p.view.header &&
        e.cells.map (·.span) == p.view.cells.map (·.span) &&
        Integrity.WholeImage.pageCovered i root e

#guard covered ordinary 2 == some true
#guard covered spilled 3 == some true

end Silmaril.Formats.Sqlite.BTree.Wire.Local.Checks
