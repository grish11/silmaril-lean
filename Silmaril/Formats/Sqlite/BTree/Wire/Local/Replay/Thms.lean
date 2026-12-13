module

public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay.Defs
public import Silmaril.Formats.Sqlite.BTree.Wire.Local.Coverage
public import Silmaril.Formats.Sqlite.BTree.Wire.Roles.Thms
public import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Thms
public import Silmaril.Prelude.Recognizer.Thms
import Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Local.Replay.Alignment

/-! # From checked annotations to local b-tree page coverage -/

public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay

open Integrity.Ownership (Claims Claim Exact)
variable {image : File.Image} {n : Nat} {e : Tree.PageEvidence}

/-- Replay supplies the matching evidence required by Local.covered_iff. -/
theorem local_witness (a : Rooted.ImagePageAt image n e) :
    ∃ p : Page (.ofImage image) n,
      readImage? image n = some p ∧ e.number = n ∧ e.kind = p.view.kind ∧
      e.header = p.view.header ∧ e.logical = p.view.forget ∧
      e.cells.map (·.span) = p.view.cells.map (·.span) :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.Replay.local_witness a

/-- Transfer the full page observation. This observation alone does not
authenticate bytes on other pages in an overflow chain. -/
theorem observed (a : Rooted.ImagePageAt image n e) {r : PageRead}
    (same : PageRead.Equiv r image.pageRead) :
    ∃ p : Page (.ofImage image) n, readImage? image n = some p ∧
      r n = some p.view.page.materialize.toList ∧ e.logical = p.view.forget := by
  obtain ⟨p, read, _, _, _, logical, _⟩ := local_witness a
  exact ⟨p, read, (same n).trans (image_pageRead read), logical⟩

theorem covered_iff (a : Rooted.ImagePageAt image n e) (root : Nat) :
    Integrity.WholeImage.pageCovered image root e = true ↔ e.header.cellCount ≠ 0 ∨ n = root :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.Replay.covered_iff a root

/-- Guarding the canonical replay by owner and empty-page context suffices.
No second space check is needed for this profile. -/
theorem profile_spec (image : File.Image) (claims : Claims) (root : Nat) :
    let guarded := fun n => if Claim.mk n (.tree root) ∈ claims.entries then
      (Rooted.imageEvidence? image n).filter (fun e => e.header.cellCount != 0 || n == root)
      else none
    Recognizer.SoundOn (fun _ => True) (profile image claims root).val guarded ∧
      Recognizer.CompleteOn (fun _ => True) (profile image claims root).val guarded :=
  Proofs.Formats.Sqlite.BTree.Wire.Local.Replay.profile_spec image claims root

theorem profile_functional (image : File.Image) (claims : Claims) (root : Nat) :
    Recognizer.FunctionalOn (fun _ => True) (profile image claims root).val :=
  (profile_spec image claims root).2.functionalOn

theorem profile_role {claims : Claims} {root : Nat} (owned : Exact (.ofImage image) claims)
    (h : (profile image claims root).val n e) :
    Roles.RoleAt (.ofImage image) claims n .btree :=
  (Roles.claimed_iff owned (by decide) (by decide)).mpr ⟨⟨n, .tree root⟩, h.1, rfl, rfl⟩

end Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay
