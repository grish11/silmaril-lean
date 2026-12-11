module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Thms
public import Silmaril.Formats.Sqlite.File.Header.Count.Thms
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire
open Silmaril.Formats.Sqlite.BTree.Wire.Local
open Silmaril.Formats.Sqlite.Integrity.Ownership (Frame)

variable {image : File.Image} {n : Nat} {p : Page (.ofImage image) n}

theorem available_iff (f : Frame) (n : Nat) :
    Available f n ↔ f.header.ValidGeometry ∧ f.pageCount ≤ 4294967294 ∧
      f.InBounds n ∧ ¬ f.Reserved n := by
  constructor
  · rintro ⟨a, reserve, bounds, free⟩
    exact ⟨⟨a.pageSize, reserve, a.usable⟩, a.limit, bounds, free⟩
  · rintro ⟨g, limit, bounds, free⟩
    exact ⟨⟨g.1, g.reserved_le, g.2.2, limit⟩, g.2.1, bounds, free⟩

theorem parsed_available_iff {file : Silmaril.Formats.Bytes}
    (parsed : File.parse? file = some image) :
    Available (.ofImage image) n ↔
      (image.page? n).isSome ∧ ¬ (Frame.ofImage image).Reserved n := by
  obtain ⟨rfl, _, counts⟩ := (File.parse?_counts_iff file image).mp parsed
  rw [image.page?_isSome counts, available_iff]
  obtain ⟨geo, _, _, _, le, limit, _⟩ := counts
  have size := Nat.le_trans le limit
  simp only [Frame.InBounds, Frame.ofImage, geo, size, true_and]
  rfl

theorem image_source (read : readImage? image n = some p) :
    image.page? n = some p.view.page ∧
      image.usablePage? n = some (Integrity.usablePrefix p.view.page p.view.usableSize) := by
  obtain ⟨bytes, hp, hr⟩ := Option.bind_eq_some_iff.mp read
  have h := (wire_iff.mp (read_iff.mp hr)).1
  have u : p.view.usableSize = image.header.usableSize := h.usable
  have fits : image.header.usableSize ≤ bytes.length := h.fits
  rw [h.source, u]
  refine ⟨hp, ?_⟩
  simp [File.Image.usablePage?, hp, File.View.sub?, fits, Integrity.usablePrefix]

theorem covered_iff (read : readImage? image n = some p) (root : Nat)
    (e : Tree.PageEvidence) (addr : e.number = n) (tag : e.kind = p.view.kind)
    (header : e.header = p.view.header)
    (spans : e.cells.map (·.span) = p.view.cells.map (·.span)) :
    Integrity.WholeImage.pageCovered image root e = true ↔
      p.view.header.cellCount ≠ 0 ∨ n = root := by
  have framed := p.reads.framed
  obtain ⟨_, _, _, empty, lower, upper, _, _, _, space⟩ := p.layout
  have fit : p.view.usableSize ≤ p.view.page.length := by
    rw [framed.usable]; exact framed.fits
  have size : (Integrity.usablePrefix p.view.page p.view.usableSize).length = p.view.usableSize :=
    Nat.min_eq_left fit
  have extents : (e.cells.toArray.map fun c => (⟨c.span.start, c.span.stop⟩ : File.Freeblocks.Span)) =
      cellSpans p.view := by
    have hm := congrArg (List.map (fun s : Span => (⟨s.start, s.stop⟩ : File.Freeblocks.Span))) spans
    simpa [cellSpans, List.map_map, Function.comp_def] using congrArg List.toArray hm
  rw [framed.array] at lower
  simp [Integrity.WholeImage.pageCovered, addr, tag, header, (image_source read).2,
    extents, size, lower, upper, space]
  grind

end Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local
