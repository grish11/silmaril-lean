module

public import Silmaril.Formats.Sqlite.BTree.Wire.Roles.Thms
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms

/-! # Page roles derived from the checked WholeImage forest

This optional adapter keeps the snapshot and its admission profile out of the
page-local API. No claims are inferred from page-type bytes. -/

public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Roles
open Integrity

variable {file : Bytes} {limits : Wire.Tree.Limits} (s : WholeImage.Snapshot file limits) {n : Nat}

theorem snapshot_partition (hn : (Ownership.Frame.ofImage s.free.image).InBounds n) :
    ∃ r, RoleAt (.ofImage s.free.image) s.claims n r ∧
      ∀ r', RoleAt (.ofImage s.free.image) s.claims n r' → r' = r :=
  partition s.owned hn

/-- Every mapped address has the parent and tag expected by the checked
forest, at the actual byte offsets given by `PointerAt`. -/
theorem snapshot_pointer (auto : s.free.image.header.autoVacuum = true)
    (hn : n ∈ (Ownership.Frame.ofImage s.free.image).unreserved) (other : n ≠ 1) :
    ∃ e ∈ PointerMap.expected s.claims (WholeImage.edgesOf s.forest.trees),
      e.page = n ∧ PointerAt s.free.image n e.entry := by
  obtain ⟨e, mem, addr, read⟩ := (s.mapped auto).entry_read hn other
  exact ⟨e, mem, addr, pointer_iff.mp read⟩

end Silmaril.Formats.Sqlite.BTree.Wire.Roles
