module

public import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs
public import Silmaril.Prelude.Recognizer.Defs

/-! # A page profile for a supplied SQLite tree owner

This optional layer depends on both rooted replay and WholeImage. The
envelope is the existing full annotation relation. Coverage and membership
in the supplied claims are additional requirements.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay
open Integrity.Ownership (Claims Claim)

/-- Restrict complete replay to the specified owner and covered pages.
The caller must separately justify the origin and exactness of the claims. -/
def profile (image : File.Image) (claims : Claims) (root : Nat) :
    Recognizer.Profile (Rooted.ImagePageAt image) :=
  Recognizer.Profile.restrict (fun n => Claim.mk n (.tree root) ∈ claims.entries)
    ⟨fun n e => Rooted.ImagePageAt image n e ∧ Integrity.WholeImage.pageCovered image root e = true,
      fun _ _ h => h.1⟩

end Silmaril.Formats.Sqlite.BTree.Wire.Local.Replay
