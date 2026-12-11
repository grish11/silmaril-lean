module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay.Defs
public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Coverage
import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Thms
import Silmaril.Prelude.Recognizer.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local.Replay

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree
open Silmaril.Formats.Sqlite.BTree.Wire Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay
open Silmaril.Formats.Sqlite.Integrity.Ownership (Claims Claim)

variable {image : File.Image} {n : Nat} {e : Tree.PageEvidence}

private theorem cell_span {v : PageView} {s : CellView × Nat} {c : Tree.CellEvidence}
    (h : Rooted.Image.CellAt image v s c) : c.span = s.1.span := by
  unfold Rooted.Image.CellAt at h
  split at h
  · rw [h]; rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h
    rfl

private theorem cell_spans {v : PageView} {slots : List (CellView × Nat)}
    {cells : List Tree.CellEvidence} (h : List.Forall₂ (Rooted.Image.CellAt image v) slots cells) :
    cells.map (·.span) = (slots.map Prod.fst).map (·.span) := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons, cell_span head, ih]

theorem local_witness (a : Rooted.ImagePageAt image n e) :
    ∃ p : Local.Page (.ofImage image) n,
      Local.readImage? image n = some p ∧ e.number = n ∧ e.kind = p.view.kind ∧
      e.header = p.view.header ∧ e.logical = p.view.forget ∧
      e.cells.map (·.span) = p.view.cells.map (·.span) := by
  obtain ⟨bytes, v, cells, children, addr, read, slots, _, rfl⟩ := a
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp (Local.projected_iff.mpr read)
  refine ⟨p, Option.bind_eq_some_iff.mpr ⟨bytes, addr, hp⟩, read.framed.number, rfl, rfl, rfl, ?_⟩
  simpa only [Rooted.Image.page, List.zipIdx_map_fst] using cell_spans slots

theorem covered_iff (a : Rooted.ImagePageAt image n e) (root : Nat) :
    Integrity.WholeImage.pageCovered image root e = true ↔ e.header.cellCount ≠ 0 ∨ n = root := by
  obtain ⟨p, read, num, tag, header, _, spans⟩ := local_witness a
  rw [Local.covered_iff read root e num tag header spans, header]

theorem profile_spec (image : File.Image) (claims : Claims) (root : Nat) :
    let guarded := fun n => if Claim.mk n (.tree root) ∈ claims.entries then
      (Rooted.imageEvidence? image n).filter (fun e => e.header.cellCount != 0 || n == root)
      else none
    Recognizer.SoundOn (fun _ => True) (profile image claims root).val guarded ∧
      Recognizer.CompleteOn (fun _ => True) (profile image claims root).val guarded := by
  apply Recognizer.sound_complete_iff.mpr
  intro n _ e
  by_cases claimed : Claim.mk n (.tree root) ∈ claims.entries
  · simp only [profile, Recognizer.Profile.restrict, Recognizer.restrict, claimed, ↓reduceIte,
      true_and, Option.filter_eq_some_iff, Rooted.imageEvidence?_iff]
    by_cases a : Rooted.ImagePageAt image n e
    · simp [a, covered_iff a root]
    · simp [a]
  · simp [profile, Recognizer.Profile.restrict, Recognizer.restrict, claimed]

end Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local.Replay
