module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Thms
public import Silmaril.Formats.Sqlite.File.Header.Count.Thms
public import Silmaril.Formats.Sqlite.File.PageRead.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs
import Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local.Coverage

/-! # Local b-tree pages in a database image

This optional bridge relates the local frame to the shared header geometry
and connects the retained view to the bytes used by WholeImage. -/

public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Local

open Integrity.Ownership (Frame)
variable {image : File.Image} {n : Nat} {p : Page (.ofImage image) n}

theorem available_iff (f : Frame) (n : Nat) :
    Available f n ↔ f.header.ValidGeometry ∧ f.pageCount ≤ 4294967294 ∧
      f.InBounds n ∧ ¬ f.Reserved n :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.available_iff f n

/-- Parsing discharges geometry and count bounds. Trailing physical pages
beyond the effective count remain unavailable. -/
theorem parsed_available_iff {file : Bytes} (parsed : File.parse? file = some image) :
    Available (.ofImage image) n ↔
      (image.page? n).isSome ∧ ¬ (Frame.ofImage image).Reserved n :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.parsed_available_iff parsed

/-- Exact source views, including the backing file and page offset. -/
theorem image_source (read : readImage? image n = some p) :
    image.page? n = some p.view.page ∧
      image.usablePage? n = some (Integrity.usablePrefix p.view.page p.view.usableSize) :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.image_source read

theorem image_pageRead (read : readImage? image n = some p) :
    image.pageRead n = some p.view.page.materialize.toList := by
  have usable : 480 ≤ image.header.pageSize - image.header.reserved := p.layout.1.1.usable
  simp [File.Image.pageRead, show image.header.pageSize ≠ 0 by omega, (image_source read).1]

/-- With matching evidence, the remaining WholeImage coverage check is
exactly the root condition on an empty page. This does not assert that
the tree assembler produced the evidence or validated its payloads. -/
theorem covered_iff (read : readImage? image n = some p) (root : Nat)
    (e : Tree.PageEvidence) (addr : e.number = n) (tag : e.kind = p.view.kind)
    (header : e.header = p.view.header)
    (spans : e.cells.map (·.span) = p.view.cells.map (·.span)) :
    Integrity.WholeImage.pageCovered image root e = true ↔
      p.view.header.cellCount ≠ 0 ∨ n = root :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.covered_iff read root e addr tag header spans

end Silmaril.Formats.Sqlite.BTree.Wire.Local
