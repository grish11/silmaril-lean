module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs

/-! Project an existing root-1 assembly without walking the file again. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.Catalog

/-- The query reader uses signed integers for keys. Leave the five fields untouched. -/
def Stored.queryRows (rows : Stored) : List (Int × List Value) :=
  rows.map fun r => (r.1.toInt, r.2)

/-- An observation of the supplied assembly in UTF-8. Check the root labels,
entry count and separator order. Byte provenance and layout require separate
evidence such as `WholeImage.ReadTree`. -/
def ofAssembly? (count : Nat) (a : BTree.Wire.Tree.Assembly) : Option Stored := do
  guard (0 < count ∧ a.root = 1 ∧ a.tree.number = 1 ∧ a.treeClaim.root = 1)
  guard (a.entries.length = (a.tree.pagesEvidence.map (·.header.cellCount)).sum)
  guard (Integrity.WholeImage.rowidOrder a.entries)
  let cells ← Integrity.WholeImage.tableCells? a
  cells.mapM (row? count)

end Silmaril.Formats.Sqlite.Schema.Catalog
