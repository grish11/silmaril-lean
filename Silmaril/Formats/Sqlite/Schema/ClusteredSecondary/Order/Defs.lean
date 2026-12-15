module

public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence.Defs

/-! Independent secondary order for the two bound BINARY ASC layouts. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Binding

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits}
  {s : Integrity.WholeImage.Snapshot file limits} (b : Binding s)

/-- Convert every field, including auxiliary fields, in traversal order. -/
def orderKeys? : Option (List Integrity.Key) := do
  let tuples ← b.tuples?
  tuples.mapM Integrity.entryOf

/-- A projection stop is distinct from a descent or a repeated complete key.
No owner projection or correspondence test gates this observation. -/
def ordered? : Option Bool :=
  b.orderKeys?.map (Integrity.adjacentOk fun x y => decide (x < y))

end Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Binding
