module

public import Silmaril.Formats.Sqlite.Vacuum.SnapshotImage.Read
public import Silmaril.Formats.Sqlite.BTree.Rowid.Write.Defs
public import Silmaril.Formats.Sqlite.Record.Write.Defs

/-! # Pure VACUUM rebuild plan

Use the landed rowid writer with the usable page size, then zero-fill the
reserved tail. This scoped builder writes neither index trees nor pointer maps.
The integrated checker used by the VDBE adapter admits neither those trees nor
images extending to the lock-byte page.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.SnapshotImage

open Silmaril.Formats

def writerError : BTree.Rowid.Write.Error → Error
  | .overflowPayload => .unsupported "rowid cell payload could not be laid out in this VACUUM slice"
  | .pageFull page => .pageFull page
  | .emptyInterior => .unsupported "empty interior rowid table output is not admitted"
  | .tooManyLeaves => .unsupported "writer depth limit exceeded"

def mapWriter {α : Type} : Except BTree.Rowid.Write.Error α → Except Error α
  | .ok value => .ok value
  | .error error => .error (writerError error)

/-- Replace only the root integer. Copy the serial types and encoded
column bodies of the other fields without transcoding the DDL. -/
def remapRoot? (row : SchemaRow) (root : Nat) : Option Bytes := do
  let record ← Record.parse? (File.View.ofBytes row.payload)
  guard (record.columns.size == 5)
  let code := Record.Write.integerCode (Int64.ofInt root)
  let columns := record.columns.toList.zipIdx
  let serials := columns.flatMap fun (col, i) =>
    (Varint.encode (UInt64.ofNat (if i == 3 then code else col.code))).toList
  let body := columns.flatMap fun (col, i) =>
    if i == 3 then be (Record.serialType code).width root else col.payload.materialize.toList
  let size := Record.Write.headerSize serials.length
  pure (Bytes.ofList ((Varint.encode (UInt64.ofNat size)).toList ++ serials ++ body))

def normalizedHeader (db : Supported) (pageCount size reserve : Nat) : List UInt8 :=
  let header := db.headerPrefix.toList
  let header := writeAt 16 2 (if size == 65536 then 1 else size) header
  let header := writeAt 20 1 reserve header
  let header := writeAt 28 4 pageCount header
  let header := writeAt 32 4 0 header
  let header := writeAt 36 4 0 header
  let header := writeAt 40 4 (db.image.header.schemaCookie + 1) header
  let header := writeAt 92 4 db.image.header.changeCounter header
  header

/-- Require a dense page plan, including page one, before materializing.
Sorting once avoids repeated linear lookups in large plans. -/
def materializePages (pageCount size reserve : Nat) (pages : List BTree.Rowid.Write.Page) : Except Error Bytes := do
  let ordered := pages.mergeSort fun a b => a.number ≤ b.number
  require (ordered.map (·.number) == List.range' 1 pageCount) .verification
  let mut data := ByteArray.empty
  let tail := (Bytes.ofList (List.replicate reserve 0)).data
  for page in ordered do
    require (page.bytes.length + reserve == size) .verification
    data := data ++ (Bytes.ofList page.bytes).data ++ tail
  pure ⟨data⟩

/-- All catalog roots are allocated before descendants. The writer takes the
usable size, so cell and overflow bounds do not consume any reserved bytes. -/
def layoutObjects (db : Supported) : Except Error BTree.Rowid.Write.Plan := do
  let usable := db.image.header.usableSize
  let mut root := 2
  let mut next := 2 + db.objects.countP (fun obj => obj.tree?.isSome)
  let mut pages := []
  let mut catalog : List BTree.Rowid.Write.Cell := []
  for obj in db.objects do
    let row := obj.schema
    match obj.tree? with
    | none => catalog := ⟨row.rowid, row.payload⟩ :: catalog
    | some tree =>
        let .table rows := tree.contents | throw (.unsupported "index tree output is not admitted")
        let cells := rows.map fun (key, payload) => ({ key, payload } : BTree.Rowid.Write.Cell)
        let plan ← mapWriter (BTree.Rowid.Write.encode usable root next [] cells)
        let payload ← fromOption .verification (remapRoot? row plan.root)
        catalog := ⟨row.rowid, payload⟩ :: catalog
        root := root + 1
        next := plan.next
        pages := plan.pages ++ pages
  let schema ← mapWriter (BTree.Rowid.Write.encode usable 1 next (List.replicate 100 0) catalog.reverse)
  pure { schema with pages := schema.pages ++ pages }

/-- Keep the source geometry and all header observations except the normal
compaction fields. The re-read check binds the result bytes to the observation. -/
def encodeSupported (db : Supported) : Except Error Bytes := do
  let h := db.image.header
  require (!h.autoVacuum) (.unsupported "pointer-map output is not admitted")
  let plan ← layoutObjects db
  let count := plan.next - 1
  require (count < h.lockPage) (.unsupported "output extends to the lock-byte page")
  let header := normalizedHeader db count h.pageSize h.reserved
  let pages := plan.pages.map fun p =>
    if p.number == 1 then { p with bytes := header ++ p.bytes.drop 100 } else p
  materializePages count h.pageSize h.reserved pages

end Silmaril.Formats.Sqlite.Vacuum.SnapshotImage
