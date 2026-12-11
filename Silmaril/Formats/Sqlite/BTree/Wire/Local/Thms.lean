module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Defs
public import Silmaril.Formats.Sqlite.File.Freeblocks.Thms
import Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local.Reader

/-! # SQLite page-local reader contracts -/

public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Local

variable {f : Integrity.Ownership.Frame} {bytes : File.View} {u n : Nat} {v : PageView}

/-- Raw framing is exact, including the identity of the backing view. -/
theorem unchecked_iff :
    readPageUnchecked? bytes u n = some v ↔ Framed bytes u n v :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.unchecked_iff

/-- The existing reader used by tree assembly adds exactly coherence. -/
theorem wire_iff :
    readPage? bytes u n = some v ↔ Framed bytes u n v ∧ v.coherentOk = true :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.wire_iff

/-- For already refined results, the wire projection loses no information. -/
theorem read_iff {p : Page f n} :
    read? f n bytes = some p ↔ readPage? bytes f.header.usableSize n = some p.view :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.read_iff

/-- Soundness and completeness for an arbitrary unrefined result. -/
theorem projected_iff :
    (read? f n bytes).map Page.view = some v ↔ Reads f n bytes v :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.projected_iff

theorem readImage_iff {image : File.Image} {p : Page (.ofImage image) n} :
    readImage? image n = some p ↔ readImagePage? image n = some p.view := by
  simp only [readImage?, readImagePage?, bind, Option.bind_eq_some_iff, read_iff]
  rfl

theorem Page.reads (p : Page f n) : Reads f n p.view.page p.view :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.page_reads p

theorem Page.reread (p : Page f n) : read? f n p.view.page = some p :=
  read_iff.mpr (wire_iff.mpr ⟨p.reads.framed, p.reads.coherent⟩)

theorem Page.freeblocks_layout (p : Page f n) :
    let v := p.view
    let usable := Integrity.usablePrefix v.page v.usableSize
    File.Freeblocks.Chain usable v.header.firstFreeblock p.freeblocks ∧
    p.freeblocks.Pairwise (fun a b => a.stop ≤ b.start) ∧
    ∀ b ∈ p.freeblocks, v.header.contentStart ≤ b.start ∧ b.start + 4 ≤ b.stop ∧
      b.stop ≤ usable.length ∧ v.header.firstFreeblock ≤ b.start :=
  File.Freeblocks.read_bounded_ordered _ _ _ _ _ p.scanned

end Silmaril.Formats.Sqlite.BTree.Wire.Local
