module

import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Overflow
import Silmaril.Formats.Sqlite.File.Image.Blob.Snapshot
import Silmaril.Formats.Sqlite.Record.Row.Thms
meta import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Overflow
meta import Silmaril.Formats.Sqlite.File.Image.Blob.Snapshot
meta import Silmaril.Formats.Sqlite.Record.Row.Thms
meta import Silmaril.Data.IncludeBytes

/-! Real page → overflow payload → exact record → row. The cell rowid
is separate from the NULL field stored for an INTEGER PRIMARY KEY. -/

namespace Silmaril.Formats.Sqlite.BTree.Wire

example {f : Integrity.Ownership.Frame} {n : Nat} (p : Local.PageBytes f n) :
    WireBytes.ofSnapshot p.toSnapshot p.size_eq = p := rfl

example (p : Integrity.Overflow.Payload) (r : Record.Wire.RecordSnapshot) :
    Snapshot.readFrom? Record.Wire.record? p = some r ↔ Blob.ValEq p r := by
  rw [Snapshot.readFrom?, Snapshot.read?_eq_some, Blob.valEq_iff_bytes_eq]
  rfl

private meta def db := include_bytes "../../../Integrity/Overflow/data/overflow-table.db"

-- Row 5 on page 11 spills through pages 9 and 10. Check the SQL fixture's
-- text independently, then re-read the retained bytes instead of re-encoding.
private meta def row5 : Option Bool := do
  let i ← File.Image.Checked.decode? db
  let p ← Local.readImage? i.image 11
  let c ← p.cell? 0
  let part ← c.view.payload?
  let full ← part.readOverflow? (.ofBytes i.image.source) (Tree.overflowGeometry i.image) p.view.page
  guard (c.view.rowid? == some 5 && full.pages == [9,10])
  guard (Blob.byteLength part == 39 && Blob.byteLength full == 986)
  let recd ← Snapshot.readFrom? Record.Wire.record? full
  let rowReader := Record.Row.values? i.image.header.encoding
  let row ← Snapshot.readFrom? rowReader recd
  let digits := String.intercalate "," ((List.range' 1 1500).map toString)
  let text := (digits.take 982).toString
  let col ← recd.value.columns[1]?
  guard (row.value == [.null, .text text] && Blob.bytes col == text.toUTF8)
  guard (Blob.byteLength col == 982 && recd.value.headerSize == 4)
  let again ← Blob.Decoder.decode? (Snapshot.codec rowReader) (Blob.bytes row)
  let fixed ← WireBytes.decode? 986 Record.Wire.record? (Blob.bytes row)
  return Blob.bytes recd.value == Blob.bytes full && Blob.bytes row == recd.data &&
    Blob.bytes fixed.toSnapshot == recd.data && again.data == recd.data && again.value == row.value &&
    (Snapshot.readFrom? Record.Wire.record? c).isNone &&
    (Snapshot.readFrom? Record.Wire.record? part).isNone &&
    (Snapshot.read? rowReader (recd.data.extract 0 985)).isNone

#guard row5 == some true

end Silmaril.Formats.Sqlite.BTree.Wire
