module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Schema.Catalog.Assembly.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Schema.Catalog.Assembly.Thms

/-! Evaluated comparisons on stock SQLite files. -/
namespace Silmaril.Formats.Sqlite.Schema.Catalog

private def mixed : Bytes := ⟨include_bytes "../data/mixed.db"⟩
private def interior : Bytes := ⟨include_bytes "../data/interior.db"⟩
private def freeblock : Bytes := ⟨include_bytes "../../../Integrity/Interior/data/schema-interior.db"⟩

private def catalog? (file : Bytes) : Option Stored := do
  let image ← File.parse? file
  let t ← (Integrity.WholeImage.readTree image {} 1).toOption
  guard (BTree.Rooted.checkImage image 1 t.assembly)
  ofAssembly? image.pageCount t.assembly

private def agree (file : Bytes) (n : Nat) : Bool := Id.run do
  let some image := File.parse? file | return false
  let some rows := catalog? file | return false
  let some table := BTree.Query.readTable? image 1 {} | return false
  return rows.length == n && read? false file == some rows &&
    table.entries == rows.queryRows &&
    rows[1]? == some (2, [.text "index", .text "sqlite_autoindex_t_1", .text "t", .integer 3, .null])

#guard agree mixed 6
#guard agree interior 8
#guard (read? true interior).isNone
#guard (read? false freeblock).isNone
-- SELECT rowid,* FROM sqlite_schema ORDER BY rowid on schema-interior.db.
private def roots : List Int64 :=
  [2, 3, 4, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28,
   29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54]

private def expected : Stored := roots.zipIdx.map fun (root, i) =>
  let name := "object_with_a_long_descriptive_name_" ++ toString i
  (Int64.ofNat (i + 1), [.text "table", .text name, .text name, .integer root,
    .text ("CREATE TABLE " ++ name ++ "(a INTEGER)")])

#guard catalog? freeblock == some expected

private def rejects : Bool := Id.run do
  let some image := File.parse? mixed | return false
  let .ok a := BTree.Wire.Tree.assembleImage image 1 | return false
  let .leaf page := a.tree | return false
  let first :: rest := page.cells | return false
  let missing := { page with cells := { first with payload? := none } :: rest }
  let reversed := { page with cells := page.cells.reverse }
  let project := ofAssembly? image.pageCount
  return (project { a with root := 2 }).isNone &&
    (project { a with tree := .leaf { page with number := 2 } }).isNone &&
    (project { a with family := .index }).isNone &&
    (project { a with tree := .leaf missing }).isNone &&
    (project { a with tree := .leaf reversed }).isNone &&
    (ofAssembly? 2 a).isNone

#guard rejects

end Silmaril.Formats.Sqlite.Schema.Catalog
