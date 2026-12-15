module

public import Silmaril.Formats.Sqlite.ExtensionABI.Defs

public section
namespace Silmaril.Proofs.SqliteExtension

open SqliteABI SqliteABI.ExtensionABI OffsetSet.Placement

variable {A : Type}

private theorem fields (t : Table) (abi : A) [ABI.Aligned abi Atom] :
    (t.layout abi).fields = t.slots.map (fun s => ABI.field abi s.signature.atom) := by
  apply List.ext_getElem
  · simp [Table.layout, CLayout.aggregate]
  · intro i h₁ h₂
    simp [Table.layout, CLayout.aggregate, CLayout.effective, Table.slot]

private theorem rowsPrefix (xs ys : List Field) (i cursor : Nat) :
    (placeFrom i cursor xs).IsPrefix (placeFrom i cursor (xs ++ ys)) := by
  induction xs generalizing i cursor with
  | nil => simp [placeFrom]
  | cons x xs ih =>
    obtain ⟨rest, h⟩ := ih (i + 1) (x.at i cursor).span.stop
    exact ⟨rest, by simp [placeFrom, h]⟩

theorem placementPrefix {t u : Table} (abi : A) [ABI.Aligned abi Atom]
    (h : t.slots.IsPrefix u.slots) :
    (t.layout abi).rows.IsPrefix (u.layout abi).rows := by
  obtain ⟨rest, hr⟩ := h
  change (place _).IsPrefix (place _)
  rw [fields, fields, ← hr, List.map_append]
  exact rowsPrefix _ _ 0 0

private theorem sysvFields (t : Table) :
    (t.layout sysv).fields = List.replicate t.slots.length (ABI.field sysv Stable.loadext.atom) := by
  rw [fields]
  exact List.map_const (b := ABI.field sysv Stable.loadext.atom) (l := t.slots)

set_option maxRecDepth 4096 in
theorem slotCount (t : Table) :
    t.slots.length = (match t with
      | .v35004 => 271 | .v35103 => 273 | .v35304 => 277 | .v35401 => 279) := by
  cases t <;> decide +kernel

set_option maxRecDepth 8192 in
theorem sysvShape (t : Table) :
    (t.layout sysv).field.toPair = (t.slots.length * 8, 8) ∧
    ((t.layout sysv).rows.map fun r => r.span.start) =
      (List.range t.slots.length).map (· * 8) := by
  change (endOffset _ true, alignment _) = _ ∧ (place _).map _ = _
  rw [sysvFields, slotCount]
  cases t <;> decide +kernel

end Silmaril.Proofs.SqliteExtension
