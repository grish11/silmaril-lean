module

public import Silmaril.Prelude.Pages.Read.Defs
public import Silmaril.Formats.Sqlite.Schema.Catalog.Assembly.Defs
public import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Defs
public import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Defs
public import Silmaril.Formats.Sqlite.Sqlar.Native.Image
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Defs

/-! Optional projection of an immutable byte source and supplied tree annotations.
See [the contract](README.md) for coverage and resource assumptions. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.CheckedSource

open BTree.Wire.Tree (Assembly)
variable {α : Type} [PageRead.ByteSource α] [PageRead.Extent α]

/-- Untrusted candidate annotations. Both must replay on the same file. -/
structure Trees where
  schema : Assembly
  archive : Assembly

/-- All rows of the ordered SQLAR table. The footprint includes overflow.
Storage classes are checked here. Payload admission belongs to the core. -/
def Represents (src : α) (a : Trees) (rows : List Row) : Prop :=
  ∃ bs : List UInt8, bs.length = PageRead.Extent.length src ∧
    (∀ i < bs.length, PageRead.ByteSource.byte? src i = bs[i]?) ∧
    ∃ image schema cat slots,
      File.parse? (Bytes.ofList bs) = some image ∧
      image.header.encoding = .utf8 ∧
      BTree.Rooted.Assembles (BTree.Rooted.ImagePageAt image) 1
        (fun n => n ∈ BTree.Rooted.footprint a.schema.tree) a.schema ∧
      Schema.Catalog.ofAssembly? image.pageCount a.schema = some schema ∧
      Native.catalog? (schema.map Prod.snd) = some cat ∧
      a.archive.family = .table ∧
      BTree.Rooted.Assembles (BTree.Rooted.ImagePageAt image) cat.table.rootPage
        (fun n => n ∈ BTree.Rooted.footprint a.archive.tree) a.archive ∧
      (BTree.Rooted.footprint a.schema.tree ++ BTree.Rooted.footprint a.archive.tree).Nodup ∧
      Integrity.WholeImage.rowidOrder a.archive.entries ∧
      BTree.Query.tableEntries? .utf8 a.archive.entries = some slots ∧
      List.Forall₂ (fun s r => Native.row? s.2 = some r) slots rows

/-- All or nothing. No prefix or failed read can produce a complete archive.
This reference adapter materializes the entire declared extent. -/
def rows? (src : α) (a : Trees) : Option (List Row) := do
  let bs ← PageRead.readExact? src 0 (PageRead.Extent.length src)
  let image ← File.parse? (Bytes.ofList bs)
  guard (image.header.encoding = .utf8 ∧ BTree.Rooted.checkImage image 1 a.schema)
  let schema ← Schema.Catalog.ofAssembly? image.pageCount a.schema
  let cat ← Native.catalog? (schema.map Prod.snd)
  guard (a.archive.family = .table ∧ BTree.Rooted.checkImage image cat.table.rootPage a.archive)
  guard (BTree.Rooted.footprint a.schema.tree ++ BTree.Rooted.footprint a.archive.tree).Nodup
  guard (Integrity.WholeImage.rowidOrder a.archive.entries)
  let slots ← BTree.Query.tableEntries? .utf8 a.archive.entries
  slots.mapM fun s => Native.row? s.2

/-- Destination lookups, reservations and vacancy remain unknown. -/
def observe? (src : α) (a : Trees) : Option Logical.Observations :=
  (rows? src a).map fun rows => { archive := rows }

end Silmaril.Formats.Sqlite.Sqlar.CheckedSource
