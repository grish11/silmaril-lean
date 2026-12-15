module

public import Silmaril.Formats.Sqlite.BTree.Wire.Roles.Defs
import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Roles
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire.Roles
open Silmaril.Formats.Sqlite.Integrity.Ownership

variable {f : Frame} {cs : Claims} {n : Nat}

theorem partition (h : Exact f cs) (hn : f.InBounds n) :
    ∃ r, RoleAt f cs n r ∧ ∀ r', RoleAt f cs n r' → r' = r := by
  unfold RoleAt
  by_cases lock : n = f.lockPage
  · simp only [ite_eq_left lock]
    exact ⟨.lockByte, ⟨hn, rfl⟩, fun _ hr => hr.2⟩
  by_cases map : f.pointerMap n = true
  · simp only [ite_eq_right lock, ite_eq_left map]
    exact ⟨.pointerMap, ⟨hn, rfl⟩, fun _ hr => hr.2⟩
  simp only [ite_eq_right lock, ite_eq_right map]
  obtain ⟨c, hc, eq⟩ := h.owner_exists hn (by simp [Frame.Reserved, lock, map])
  refine ⟨c.role.kind, ⟨hn, c, hc, eq, rfl⟩, ?_⟩
  rintro _ ⟨_, d, hd, ed, rfl⟩
  rw [h.owner_unique hd hc (ed.trans eq.symm)]

theorem claimed_iff (h : Exact f cs) {r : File.PageRole}
    (hl : r ≠ .lockByte) (hm : r ≠ .pointerMap) :
    RoleAt f cs n r ↔ ∃ c ∈ cs.entries, c.page = n ∧ c.role.kind = r := by
  constructor
  · rintro ⟨_, hr⟩
    split at hr
    · contradiction
    split at hr
    · contradiction
    · exact hr
  · rintro ⟨c, hc, eq, role⟩
    have mem : n ∈ cs.pages := List.mem_map.mpr ⟨c, hc, eq⟩
    have free := h.unreserved n mem
    simp only [Frame.Reserved, not_or] at free
    simp only [RoleAt, ite_eq_right free.1, ite_eq_right free.2]
    exact ⟨h.inBounds n mem, c, hc, eq, role⟩

end Silmaril.Proofs.Formats.Sqlite.BTree.Wire.Roles
