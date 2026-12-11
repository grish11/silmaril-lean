module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Space.Defs
public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Thms
import Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local.Space.Partition

public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Local

variable {f : Integrity.Ownership.Frame} {n : Nat}

/-- No extent occurs twice, even across the three classes. -/
theorem Page.space_nodup (p : Page f n) (h : p.DocumentedSpace) :
    (p.extents ++ p.fragmentSpans).Nodup :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.Space.nodup p h

/-- Every content byte is in exactly one cell, freeblock or fragment span. -/
theorem Page.space_partition (p : Page f n) (h : p.DocumentedSpace)
    {i : Nat} (lo : p.view.header.contentStart ≤ i) (hi : i < p.view.usableSize) :
    ∃ s ∈ p.extents ++ p.fragmentSpans, (s.start ≤ i ∧ i < s.stop) ∧
      ∀ t ∈ p.extents ++ p.fragmentSpans, t.start ≤ i → i < t.stop → t = s :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.Space.partition p h lo hi

/-- Clients can opt in without changing the local reader. -/
theorem documented_iff {image : File.Image} {p : Page (.ofImage image) n} :
    (readImage? image n).filter (fun q => decide q.DocumentedSpace) = some p ↔
      readImagePage? image n = some p.view ∧ p.DocumentedSpace := by
  simp only [Option.filter_eq_some_iff, readImage_iff, decide_eq_true_eq]

end Silmaril.Formats.Sqlite.BTree.Wire.Local
