module

import Silmaril.Formats.Sqlite.Sqlar.CheckedSource.Thms
meta import Silmaril.Formats.Sqlite.File.PageRead.Defs
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Sqlar.CheckedSource.Defs
meta import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval

namespace Silmaril.Formats.Sqlite.Sqlar.CheckedSource

meta section
open BTree.Wire.Tree (assembleBytes)

private def source : ByteArray := include_bytes "data/archive.db"
private def candidate (root : Nat) : Option Trees := do
  let schema ← (assembleBytes ⟨source⟩ 1).toOption
  let archive ← (assembleBytes ⟨source⟩ root).toOption
  return ⟨schema, archive⟩

private def large : Row := ⟨"z", 33188, 42, 600, .blob ⟨Array.replicate 600 0⟩⟩
private def small : Row := ⟨"a", 33152, 0, 2, .blob "hi".toUTF8⟩
private def extract : Request := ⟨.extract, false, ["a"], true, false, false⟩

-- Rowid order differs from name order. The first member spills onto page 4.
#guard (candidate 2).any fun a => a.archive.overflowClaims.flatMap (·.pages) == [4]
#guard (candidate 2).bind (rows? source) == some [large, small]
#guard (candidate 2).bind (rows? source.data.toList) == some [large, small]

-- The shared view adapter exposes just its visible extent.
private def view := File.View.ofBytes ⟨source⟩
#guard (candidate 2).bind (rows? view) == some [large, small]
#guard (view.sub? 0 (source.size - 1)).any fun part =>
  (candidate 2).any fun a => (observe? part a).isNone

private def observed := (candidate 2).bind (observe? source)
#guard observed.any fun o =>
  Logical.check Logical.supported ⟨.list, false, [], true, false, false⟩ o
    (.ok (.listed [small, large]))
#guard observed.any fun o =>
  Logical.check Logical.supported extract o (.error .insufficientObservations)
#guard observed.any fun o =>
  Logical.check Logical.supported extract { o with vacant := ["a"] }
    (.ok (.extracted ["a"] [("a", ⟨.file "hi".toUTF8, some 384, some 0⟩)]))

#guard (candidate 2).any fun a => (observe? source { a with schema := a.archive }).isNone

-- A valid annotation for a different table or for the automatic index is insufficient.
#guard (candidate 1).any fun a => (observe? source a).isNone
#guard (candidate 3).any fun a => (observe? source a).isNone

-- Missing or changed overflow bytes must not produce an archive prefix.
private structure Hole where
  offset : Nat

private instance : PageRead.ByteSource Hole where
  byte? h i := if h.offset = i then none else source[i]?

private instance : PageRead.Extent Hole where
  length _ := source.size

#guard (candidate 2).any fun a => (observe? (Hole.mk 1540) a).isNone
#guard (candidate 2).any fun a => (observe? (source.set! 1540 1) a).isNone

#print axioms rows_iff
#print axioms Represents.unique
#print axioms Represents.ordered
#print axioms Represents.record_replay
#print axioms observe_iff
#print axioms observe_graph
#print axioms observe_transfer
#print axioms observe_facts
#print axioms observe_sound

end
end Silmaril.Formats.Sqlite.Sqlar.CheckedSource
