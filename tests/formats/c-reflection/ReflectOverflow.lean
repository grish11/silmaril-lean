module

import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Thms
import Silmaril.Formats.Sqlite.Record.Row.Thms
meta import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Thms
meta import Silmaril.Formats.Sqlite.BTree.Wire.Tree.Defs
meta import Silmaril.Formats.Sqlite.Record.Row.Thms
meta import Silmaril.Data.IncludeBytes

open Silmaril Formats.Sqlite
namespace ReflectOverflow

theorem preserved (p : Integrity.Overflow.Payload) (r : Record.Wire.RecordSnapshot)
    (enc : File.TextEncoding) (s : Snapshot (Record.Row.values? enc))
    (hr : Snapshot.readFrom? Record.Wire.record? p = some r)
    (hs : Snapshot.readFrom? (Record.Row.values? enc) r = some s) :
    Blob.bytes p = s.data :=
  (Snapshot.read?_eq_some.mp hr).trans (Snapshot.read?_eq_some.mp hs)

private meta def db :=
  include_bytes "../../../Silmaril/Formats/Sqlite/Integrity/Overflow/data/overflow-table.db"

-- The fixture's SQL inserts a 982-byte text prefix at rowid 5. The INTEGER
-- PRIMARY KEY alias occupies a NULL serial code in the stored record.
private meta def checkRow : Option Bool := do
  let i ← File.Image.Checked.decode? db
  let page ← BTree.Wire.Local.readImage? i.image 11
  let cell ← page.cell? 0
  let v ← cell.view.payload?
  guard (cell.view.rowid? == some 5 && v.localLength == 39)
  guard (Snapshot.readFrom? Record.Wire.record? v).isNone
  let p ← v.readOverflow? (.ofBytes i.image.source) (BTree.Wire.Tree.overflowGeometry i.image) page.view.page
  guard (p.pages == [9, 10])
  let r ← Snapshot.readFrom? Record.Wire.record? p
  let s ← Snapshot.readFrom? (Record.Row.values? i.image.header.encoding) r
  let digits := String.intercalate "," ((List.range 1500).map fun j => toString (j + 1))
  let text := (digits.take 982).toString
  let expected := (⟨#[4, 0, 0x8f, 0x39]⟩ : ByteArray) ++ text.toUTF8
  return Blob.bytes p == expected && r.data == expected && s.data == expected &&
    s.value == [.null, .text text]

#guard checkRow == some true

end ReflectOverflow
