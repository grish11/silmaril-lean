module

public import Silmaril.Formats.Sqlite.Vacuum.Read
public import Silmaril.Formats.Sqlite.Record.Write.Defs

/-! # Pure VACUUM rebuild plan

Given an admitted source interpretation, this module constructs compact bytes:
it drops admitted freelist pages, remaps roots densely and re-encodes schema rows
with the remapped rootpages. No filesystem operation is performed here.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

def Supported.observation (db : Supported) : Observation :=
  { schema := (db.schemaRows.zipIdx.map fun (row, index) =>
      (row.rowid, row.type, row.name, row.tableName, compactRoot index, row.sql))
    tables := (db.pages.zipIdx.map fun (page, index) =>
      { rootPage := compactRoot index
        rows := page.cells.map fun cell => (cell.rowid, cell.values) }) }

def tableCellBytes (cell : TableCell) : List UInt8 :=
  let data := (Varint.encode (UInt64.ofNat cell.payload.length)).toList ++
    (Varint.encode cell.rowid.toUInt64).toList ++ cell.payload.toList
  data ++ List.replicate (4 - data.length) 0

def layoutTablePage (pageSize number : Nat) (leading : List UInt8) (cells : List TableCell) : Except Error (List UInt8) := do
  let cellBytes := cells.map tableCellBytes
  let contents := cellBytes.flatten
  let start := pageSize - contents.length
  let used := leading.length + 8 + 2 * cells.length
  if used + contents.length ≤ pageSize then
    let offsets := cellBytes.foldl (fun (acc : List Nat × Nat) cell => (acc.1 ++ [acc.2], acc.2 + cell.length)) ([], start) |>.1
    pure (leading ++ [13, 0, 0] ++ be 2 cells.length ++ be 2 (if pageSize = 65536 ∧ start = 65536 then 0 else start) ++ [0] ++
      offsets.flatMap (be 2) ++ List.replicate (start - used) 0 ++ contents)
  else
    throw (.pageFull number)

def compactSchemaCell (row : SchemaRow) (rootPage : Nat) : Except Error TableCell := do
  let payload ← fromOption (.unsupported s!"schema row too large after root remap: {row.name}")
    (Record.Write.local? [.text row.type, .text row.name, .text row.tableName,
      .integer (Int64.ofInt rootPage), .text row.sql])
  pure { rowid := row.rowid, payload := Bytes.ofList payload, values := [] }

def normalizedHeader (db : Supported) : List UInt8 :=
  let header := db.headerPrefix.toList
  let header := writeAt 28 4 (db.pages.length + 1) header
  let header := writeAt 32 4 0 header
  let header := writeAt 36 4 0 header
  let header := writeAt 40 4 (db.image.header.schemaCookie + 1) header
  let header := writeAt 92 4 db.image.header.changeCounter header
  header

def encodeSupported (db : Supported) : Except Error Bytes := do
  let schemaCells ← db.schemaRows.zipIdx.mapM fun (row, index) => compactSchemaCell row (compactRoot index)
  let schema ← layoutTablePage db.image.header.pageSize 1 (normalizedHeader db) schemaCells
  let pages ← db.pages.zipIdx.mapM fun (page, index) => layoutTablePage db.image.header.pageSize (compactRoot index) [] page.cells
  pure (Bytes.ofList (schema ++ pages.flatten))

end Silmaril.Formats.Sqlite.Vacuum
