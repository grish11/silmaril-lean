module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Defs

/-! # Optional SQLite fragment and freeblock profile

[SQLite §1.6](https://www.sqlite.org/fileformat.html#b_tree_pages) describes
fragments of 1–3 bytes and at least one cell before the first freeblock.
Some stock images pass aggregate accounting without these properties.
This module has no effect on the existing page readers or integrity profiles.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Local

variable {f : Integrity.Ownership.Frame} {n : Nat}

/-- Physical extents of cells and freeblocks, before sorting. The original
view retains the cells in pointer order. -/
def Page.extents (p : Page f n) : List File.Freeblocks.Span :=
  (cellSpans p.view).toList ++ p.freeblocks

/-- Gaps between sorted extents, including leading and trailing gaps. -/
def gaps (lo hi : Nat) : List File.Freeblocks.Span → List File.Freeblocks.Span
  | [] => if lo < hi then [⟨lo, hi⟩] else []
  | s :: rest =>
    let tail := gaps s.stop hi rest
    if lo < s.start then ⟨lo, s.start⟩ :: tail else tail

/-- The unallocated area before content and the reserved tail are excluded. -/
def Page.fragmentSpans (p : Page f n) : List File.Freeblocks.Span :=
  gaps p.view.header.contentStart p.view.usableSize (p.extents.mergeSort (·.start ≤ ·.start))

/-- The optional profile checks an exact partition with the existing
freeblock cover predicate. It accounts for the fragments individually. -/
def Page.DocumentedSpace (p : Page f n) : Prop :=
  let h := p.view.header
  let fragments := p.fragmentSpans
  File.Freeblocks.covers h.contentStart p.view.usableSize
    ((p.extents ++ fragments).mergeSort (·.start ≤ ·.start)) = true ∧
  (∀ g ∈ fragments, 1 ≤ g.stop - g.start ∧ g.stop - g.start ≤ 3) ∧
  (fragments.map fun g => g.stop - g.start).sum = h.fragmented ∧ h.fragmented ≤ 60 ∧
  (h.firstFreeblock = 0 ∨ ∃ c ∈ p.view.cells, c.span.stop ≤ h.firstFreeblock)

instance (p : Page f n) : Decidable p.DocumentedSpace := by
  unfold Page.DocumentedSpace; infer_instance

end Silmaril.Formats.Sqlite.BTree.Wire.Local
