module

public import Silmaril.Formats.Sqlite.BTree.Wire.Roles.Defs
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Thms
import Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Roles.Partition
import Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Roles.Maps
import Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Roles.Overflow

/-! # Role partition and wire contracts for map and overflow pages -/

public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Roles
open Integrity.Ownership (Frame Claims Exact)
open Integrity.Overflow (ChainAt readChain?)

variable {f : Frame} {cs : Claims} {image : File.Image} {n remaining : Nat}
  {e : File.PointerEntry} {pages : List Nat} {bytes : List UInt8}

/-- Includes reserved addresses, which have a class but no owner. -/
theorem partition (h : Exact f cs) (hn : f.InBounds n) :
    ∃ r, RoleAt f cs n r ∧ ∀ r', RoleAt f cs n r' → r' = r :=
  Proofs.Formats.Sqlite.BTree.Wire.Roles.partition h hn

/-- For all four owned classes, membership is exactly a matching claim. -/
theorem claimed_iff (h : Exact f cs) {r : File.PageRole}
    (hl : r ≠ .lockByte) (hm : r ≠ .pointerMap) :
    RoleAt f cs n r ↔ ∃ c ∈ cs.entries, c.page = n ∧ c.role.kind = r :=
  Proofs.Formats.Sqlite.BTree.Wire.Roles.claimed_iff h hl hm

theorem pointer_iff :
    File.pointerEntry? image n = some e ↔ PointerAt image n e :=
  Proofs.Formats.Sqlite.BTree.Wire.Roles.pointer_iff

/-- All five bytes fit, including when the lock page displaces the map. -/
theorem PointerAt.bounded (a : PointerAt image n e) :
    slot image.header n + 5 ≤ image.header.usableSize :=
  Proofs.Formats.Sqlite.BTree.Wire.Roles.slot_bounded _ _ a.lower a.afterMap

theorem PointerAt.map_role (a : PointerAt image n e)
    (usable : 480 ≤ image.header.usableSize) (claims : Claims) :
    RoleAt (.ofImage image) claims (File.pointerMapPage image.header n) .pointerMap :=
  Proofs.Formats.Sqlite.BTree.Wire.Roles.map_role a usable claims

/-- Decompose or assemble one step of the existing chain relation at the
same address and geometry as the wire tree reader. -/
theorem chain_iff :
    let g := Tree.overflowGeometry image
    let file := File.View.ofBytes image.source
    ChainAt file g n remaining pages bytes ↔
      (pages = [n] ∧ OverflowAt image n remaining 0 bytes) ∨
      ∃ next chunk rest tail, next ≠ 0 ∧ OverflowAt image n remaining next chunk ∧
        ChainAt file g next (remaining - g.content) rest tail ∧
        pages = n :: rest ∧ bytes = chunk ++ tail :=
  Proofs.Formats.Sqlite.BTree.Wire.Roles.chain_iff

/-- The effective page count suffices as fuel. Together with `chain_iff`
this characterizes the canonical reader by its page-local steps. -/
theorem readChain_iff :
    let g := Tree.overflowGeometry image
    let file := File.View.ofBytes image.source
    readChain? file g image.pageCount n remaining = some (pages, bytes) ↔
      ChainAt file g n remaining pages bytes :=
  ⟨Integrity.Overflow.readChain?_sound, fun h =>
    Integrity.Overflow.readChain?_complete h (Integrity.Overflow.chainAt_length_le_pageCount h)⟩

end Silmaril.Formats.Sqlite.BTree.Wire.Roles
