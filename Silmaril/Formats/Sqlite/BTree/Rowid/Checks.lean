module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.BTree.Rowid.Defs

/-!
# Rowid cursor regression checks

The success-path fixtures in `data/` are stock SQLite database files. These
checks parse their bytes directly, open root page 2, and stream the table rows
with `Cursor.next`; there is no fallback to a repacked or synthetic sample.
Small byte patches are used only for malformed-input and guard-failure examples.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Silmaril.Formats.Sqlite.BTree.Rowid.Checks

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Rowid

def signedOverflowFile : Bytes := ⟨include_bytes "data/rowid-signed-overflow.db"⟩
def page4096File : Bytes := ⟨include_bytes "data/rowid-page4096.db"⟩

def patch (bytes : Bytes) (offset : Nat) (value : UInt8) : Bytes :=
  ⟨bytes.data.set! offset value⟩

def pageType? (bytes : Bytes) (number : Nat) : Option Nat := do
  let image ← File.parse? bytes
  let page ← image.usablePage? number
  (page.get? (Silmaril.Formats.Sqlite.Integrity.headerOffset number)).map UInt8.toNat

def collectRows : Nat → Cursor → Except Error (List (Int × List Value))
  | 0, _ => throw .pageLimit
  | fuel + 1, cursor => do
      match ← Cursor.next cursor with
      | none => return []
      | some (rowid, record, next) =>
          let some values := record.values? .utf8 | throw (.record rowid)
          return (rowid.toInt, values.toList) :: (← collectRows fuel next)

def rows? (bytes : Bytes) (root : Nat) (limits : Limits) (fuel : Nat) :
    Option (List (Int × List Value)) := do
  let image ← File.parse? bytes
  (do
    let cursor ← openCursor image root limits
    collectRows fuel cursor).toOption

def error? (bytes : Bytes) (root : Nat) (limits : Limits) (fuel : Nat) : Option Error := do
  let image ← File.parse? bytes
  match openCursor image root limits with
  | .error e => some e
  | .ok cursor =>
      match collectRows fuel cursor with
      | .error e => some e
      | .ok _ => none

def firstRowid? (bytes : Bytes) (root : Nat) : Option Int := do
  let image ← File.parse? bytes
  match openCursor image root {} with
  | .error _ => none
  | .ok cursor =>
      match Cursor.next cursor with
      | .error _ => none
      | .ok none => none
      | .ok (some (rowid, _, _)) => some rowid.toInt

def valuesAt (key : Int) (rows : List (Int × List Value)) : Option (List Value) :=
  (rows.find? fun row => row.1 == key).map Prod.snd

def textShapeAt (key : Int) (rows : List (Int × List Value)) : Option (Nat × String) :=
  match valuesAt key rows with
  | some [.text text] => some (text.length, String.ofList (text.toList.take 9))
  | _ => none

def signedExpected : List Int :=
  [-9223372036854775808, -1000] ++
    (List.range 161).map (fun i => (i : Int) - 80) ++
    [128, 300, 9223372036854775807]

/-! ## Stock-file success path: page size, interior tree, overflow and signed rowids -/

#guard (File.parse? signedOverflowFile).map (fun image =>
    (image.header.pageSize, image.pageCount, image.header.readVersion, image.header.writeVersion)) ==
  some (512, 12, 1, 1)
#guard pageType? signedOverflowFile 2 == some 5
#guard pageType? signedOverflowFile 10 == some 0
#guard (rows? signedOverflowFile 2 {} 220).map (·.map Prod.fst) == some signedExpected
#guard (rows? signedOverflowFile 2 {} 220).bind (textShapeAt 300 ·) == some (1409, "overflow:")
#guard (rows? signedOverflowFile 2 {} 220).bind (valuesAt (-9223372036854775808) ·) ==
  some [.text "min64"]
#guard (rows? signedOverflowFile 2 {} 220).bind (valuesAt 9223372036854775807 ·) ==
  some [.text "max64"]

#guard (File.parse? page4096File).map (fun image => (image.header.pageSize, image.pageCount)) ==
  some (4096, 2)
#guard pageType? page4096File 2 == some 13
#guard (rows? page4096File 2 {} 20).map (·.map Prod.fst) == some [-2, 1, 127, 128]
#guard (rows? page4096File 2 {} 20).bind (valuesAt 128 ·) ==
  some [.text "two-byte-boundary"]

/-! ## Fragment accounting on unmodified SQLite 3.54.1 leaves -/

def fragmentsFile : Bytes := ⟨include_bytes "data/rowid-fragments.db"⟩
def firstBlockFile : Bytes := ⟨include_bytes "data/rowid-first-block.db"⟩

-- The INTEGER PRIMARY KEY slot in the raw record is NULL.
def blobRows (count stride : Nat) (size : Nat → Nat) : List (Int × List Value) :=
  ((List.range' 1 count).filter (fun i => i % stride != 0)).map fun i =>
    (Int.ofNat i, [.null, .blob (Bytes.ofList (List.replicate (size i) 0))])

-- Page four has a four-byte gap [162,166) and a one-byte gap at 315.
#guard rows? fragmentsFile 2 {} 74 ==
  some (blobRows 73 5 fun i => (i * 53 + 11) % 39 + 8)
#guard error? (patch fragmentsFile (3 * 512 + 7) 4) 2 {} 74 == some (.layout 4)

-- Page three starts with three fragment bytes followed by [152,209).
#guard rows? firstBlockFile 2 {} 83 ==
  some (blobRows 82 4 fun i => (i * 43 + 8) % 48 + 8)
-- Extend the block into a cell, then separately beyond the usable page.
#guard error? (patch firstBlockFile (2 * 512 + 155) 58) 2 {} 83 == some (.layout 3)
#guard error? (patch firstBlockFile (2 * 512 + 154) 2) 2 {} 83 == some (.layout 3)

-- Split the block into [152,156) and [159,209). Even with a matching
-- fragment total, a three-byte space between freeblocks is forbidden.
def closeBlocksFile : Bytes :=
  let p := 2 * 512
  let a := patch (patch firstBlockFile (p + 153) 159) (p + 155) 4
  let b := patch (patch (patch a (p + 159) 0) (p + 160) 0) (p + 161) 0
  patch (patch b (p + 162) 50) (p + 7) 6

#guard error? closeBlocksFile 2 {} 83 == some (.layout 3)

/-! ## Explicit resource bounds -/

#guard error? signedOverflowFile 2 { maxDepth := 1 } 220 == some (.depth 3)
#guard error? signedOverflowFile 2 { maxPages := 1 } 220 == some .pageLimit
#guard error? signedOverflowFile 2 { maxPayloadBytes := 2 } 220 ==
  some (.payloadLimit)
#guard error? signedOverflowFile 2 { maxHeaderBytes := 1 } 220 ==
  some (.headerLimit)

/-! ## Malformed-input rejections from small non-exploit patches -/

-- WAL-format version is parsed as an image but rejected by the read-only cursor contract.
#guard error? (patch signedOverflowFile 18 2) 2 {} 220 == some .formatVersion
-- Root page 2 is required to be a table leaf or table interior, not an index leaf.
#guard error? (patch signedOverflowFile 512 10) 2 {} 220 == some (.pageKind 2)
-- An oversized root cell count makes the pointer array cross the content area.
#guard error? (patch (patch signedOverflowFile 515 255) 516 255) 2 {} 220 ==
  some (.layout 2)
-- The first cell's record header-size varint is patched to zero.
#guard error? (patch signedOverflowFile 1529 0) 2 {} 220 ==
  some (.record (-9223372036854775808))
-- The final overflow page is patched to point onward after the expected chain length.
#guard error? (patch signedOverflowFile 5120 3) 2 {} 220 == some (.overflow 300)
#guard error? signedOverflowFile 13 {} 220 == some (.pageReference 13)

/-! ## Lazy prefix: early rows do not validate later pages -/

-- Page 4 is not visited while opening the cursor or reading the first leaf's first row.
def laterPageKindBrokenFile : Bytes := patch signedOverflowFile 1536 0

#guard firstRowid? laterPageKindBrokenFile 2 == some (-9223372036854775808)
#guard error? laterPageKindBrokenFile 2 {} 220 == some (.pageKind 4)

end Silmaril.Formats.Sqlite.BTree.Rowid.Checks
