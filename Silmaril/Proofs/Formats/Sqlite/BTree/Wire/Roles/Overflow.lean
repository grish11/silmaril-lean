module

public import Silmaril.Formats.Sqlite.BTree.Wire.Roles.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Roles
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire
open Silmaril.Formats.Sqlite.BTree.Wire.Roles
open Silmaril.Formats.Sqlite.Integrity.Overflow

variable {image : File.Image} {n remaining : Nat} {pages : List Nat} {bytes : List UInt8}

private theorem page_iff {v : File.View} :
    image.page? n = some v ↔ InRange (Tree.overflowGeometry image) n ∧
      pageView? (.ofBytes image.source) (Tree.overflowGeometry image) n = some v := by
  simp [File.Image.page?, InRange, Tree.overflowGeometry, pageView?]
  grind

private theorem start_positive {file : File.View} {g : Geometry}
    (h : ChainAt file g n remaining pages bytes) : 0 < n := by
  cases h with
  | last range => exact range.1
  | next range => exact range.1

theorem chain_iff :
    let g := Tree.overflowGeometry image
    let file := File.View.ofBytes image.source
    ChainAt file g n remaining pages bytes ↔
      (pages = [n] ∧ OverflowAt image n remaining 0 bytes) ∨
      ∃ next chunk rest tail, next ≠ 0 ∧ OverflowAt image n remaining next chunk ∧
        ChainAt file g next (remaining - g.content) rest tail ∧
        pages = n :: rest ∧ bytes = chunk ++ tail := by
  dsimp only
  constructor
  · intro h
    cases h with
    | last range inFile positive fits link data =>
      exact .inl ⟨rfl, positive, ⟨fun _ => fits, fun _ => rfl⟩,
        _, page_iff.mpr ⟨range, inFile⟩, link, by rwa [Nat.min_eq_left fits]⟩
    | next range inFile more link data rest =>
      have pos := start_positive rest
      refine .inr ⟨_, _, _, _, Nat.ne_of_gt pos, ?_, rest, rfl, rfl⟩
      exact ⟨by omega, by omega, _, page_iff.mpr ⟨range, inFile⟩, link,
        by rwa [Nat.min_eq_right (Nat.le_of_lt more)]⟩
  · rintro (⟨rfl, h⟩ | ⟨_, _, _, _, nz, h, rest, rfl, rfl⟩)
    · obtain ⟨v, hv, link, data⟩ := h.fields
      obtain ⟨range, inFile⟩ := page_iff.mp hv
      have fits := h.terminal.mp rfl
      rw [Nat.min_eq_left fits] at data
      exact .last range inFile h.positive fits link data
    · obtain ⟨v, hv, link, data⟩ := h.fields
      obtain ⟨range, inFile⟩ := page_iff.mp hv
      have more := Nat.lt_of_not_ge (fun fits => nz (h.terminal.mpr fits))
      rw [Nat.min_eq_right (Nat.le_of_lt more)] at data
      exact .next range inFile more link data rest

end Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Roles
