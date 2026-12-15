module

public import Silmaril.Formats.Sqlite.BTree.Wire.Tree.Defs

/-! # SQLite page roles and non-b-tree page formats

The six classes are the existing `File.PageRole`. Roles are derived
from reservations and claims. The local byte relations below are independent
of those claims. See [SQLite file format §§1.4–1.8](https://www.sqlite.org/fileformat.html).
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Roles

open Integrity.Ownership (Frame Claims)

/-- The set of addresses of each role. The partition theorem requires
`Ownership.Exact`; the origin of the claims is a separate premise. -/
def RoleAt (f : Frame) (claims : Claims) (n : Nat) (role : File.PageRole) : Prop :=
  f.InBounds n ∧
    if n = f.lockPage then role = .lockByte
    else if f.pointerMap n then role = .pointerMap
    else ∃ c ∈ claims.entries, c.page = n ∧ c.role.kind = role

instance (f : Frame) (claims : Claims) (n : Nat) (role : File.PageRole) :
    Decidable (RoleAt f claims n role) := by
  unfold RoleAt; infer_instance

/-- Offset in the usable prefix of the map page covering address `n`.
Only meaningful for a mapped address. -/
def slot (h : File.Header) (n : Nat) : Nat :=
  (n - File.pointerMapPage h n - 1) * 5

/-- Roots and free pages have no back-link. A first spill, continuation
or b-tree child must have a parent. The caller checks *which* parent. -/
def ParentOk (entry : File.PointerEntry) : Prop :=
  match entry.kind with
  | .root | .free => entry.parent = 0
  | .firstOverflow | .nextOverflow | .btreeChild => entry.parent ≠ 0

/-- Local meaning of a pointer-map entry, indexed by the *described*
page. The lock page, map pages and page one have no entries. -/
structure PointerAt (image : File.Image) (n : Nat) (entry : File.PointerEntry) : Prop where
  auto : image.header.autoVacuum = true
  lower : 3 ≤ n
  upper : n ≤ image.pageCount
  unlocked : n ≠ image.header.lockPage
  afterMap : File.pointerMapPage image.header n < n
  fields : ∃ view, image.usablePage? (File.pointerMapPage image.header n) = some view ∧
    (view.be? (slot image.header n) 1).bind File.PointerKind.ofNat? = some entry.kind ∧
    view.be? (slot image.header n + 1) 4 = some entry.parent
  bound : entry.parent ≤ image.pageCount
  parent : ParentOk entry

/-- One overflow page in the context of the number of bytes still needed.
Only the contributed payload bytes are observed. The link is big-endian,
with zero marking the last page. This is the local part of `ChainAt`. -/
structure OverflowAt (image : File.Image) (n remaining next : Nat)
    (chunk : List UInt8) : Prop where
  positive : 0 < remaining
  terminal : next = 0 ↔ remaining ≤ (Tree.overflowGeometry image).content
  fields : ∃ view, image.page? n = some view ∧ view.be? 0 4 = some next ∧
    Integrity.Overflow.slice view 4 (min remaining (Tree.overflowGeometry image).content) = some chunk

end Silmaril.Formats.Sqlite.BTree.Wire.Roles
