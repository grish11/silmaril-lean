module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Defs
import all Silmaril.Proofs.Formats.Parquet.Footer.Validation.FlatInt32
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms

namespace Silmaril.Proofs.Formats.Parquet.Footer.Wire.Fixed

open Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Footer
open Silmaril.Formats.Parquet.Footer.Wire.Fixed
open Silmaril.Proofs.Formats.Parquet.Footer.Validation.FlatInt32 (project ok_bind columns_ok groups_ok)
open ListNames

private def field (e : SchemaElement) := ([e.name], PhysicalType.fixedLenByteArray)

/-- The only open group is the root. Its remaining count tracks the
unvisited leaves, whose names are disjoint from the names already seen. -/
private theorem flat_loop {depth : Nat} (depthFits : 1 < depth) (leaves : List SchemaElement)
    (distinct : (leaves.map (·.name)).Nodup)
    (valid : ∀ e ∈ leaves, ∃ layout width, ByteStreamSplitPage.V2Fixed.Leaf e layout width)
    (ordinal : Nat) (seen : List String) (acc : List (List String × PhysicalType))
    (fresh : ∀ leaf ∈ leaves, leaf.name ∉ seen) :
    listGo project depth leaves ordinal [⟨[], leaves.length, seen⟩] acc =
      .ok (acc.reverse ++ leaves.map field) := by
  induction leaves generalizing ordinal seen acc with
  | nil => simp [listGo, pure, Except.pure]
  | cons l ls ih =>
    obtain ⟨layout, width, leaf⟩ := valid l (by simp)
    have named := fresh l (by simp)
    have present : l.repetition.isNone = false := by simp [leaf.repetition]
    obtain ⟨unique, rest⟩ := List.nodup_cons.mp distinct
    have newNames : ∀ leaf ∈ ls, leaf.name ∉ l.name :: seen := by
      intro leaf mem
      simp only [List.mem_cons, not_or]
      exact ⟨fun eq => unique (List.mem_map.mpr ⟨leaf, mem, eq⟩), fresh leaf (by simp [mem])⟩
    have next := ih rest (fun leaf mem => valid leaf (by simp [mem])) (ordinal + 1)
      (l.name :: seen) (field l :: acc) newNames
    have positive : ¬l.typeLength.getD 0 ≤ 0 := by
      rw [leaf.declared]
      simpa using Nat.ne_of_gt leaf.positive
    rw [listGo.eq_def]
    simp [named, present, Nat.not_le.mpr depthFits, leaf.physical, leaf.arity, positive, project, field] at next ⊢
    exact next

private theorem schemaLeaves_fixed {depth : Nat} {schema : List SchemaElement}
    (flat : Flat schema) (depthFits : 1 < depth) :
    schemaLeaves depth schema = .ok (schema.tail.map (fun l => ([l.name], PhysicalType.fixedLenByteArray))) := by
  obtain ⟨root, leaves, rfl, physical, size, rep, arity, nonempty, distinct, valid⟩ := flat
  have loop := flat_loop depthFits leaves distinct valid 1 [] [] (by simp)
  unfold project field at loop
  unfold schemaLeaves
  rw [schemaLeavesWith_eq]
  have count : leaves ≠ [] := by intro eq; simp [eq] at nonempty
  have depthPos : depth ≠ 0 := by omega
  rcases rep with h | h <;>
    simpa [schemaLeavesWithList, physical, size, arity, h, count, depthPos] using loop

public theorem validate_fixed {start depth : Nat} {metadata : Metadata} (valid : Valid start depth metadata) :
    validate start depth metadata = .ok () := by
  have version : ¬ (metadata.version ≠ 1 ∧ metadata.version ≠ 2) := by have := valid.version; omega
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq, version, ↓reduceIte,
    schemaLeaves_fixed valid.schema valid.depthFits, ok_bind]
  rw [groups_ok]
  · simp [ok_bind, ← valid.rows, pure, Except.pure]
  · intro g mem k
    obtain ⟨rows, size, paths, cols⟩ := valid.groups g mem
    simp only [Int.not_lt.mpr rows, Int.not_lt.mpr size, paths, ne_eq, not_true_eq_false, ↓reduceIte,
      columns_ok _ cols, ok_bind]
    rfl

end Silmaril.Proofs.Formats.Parquet.Footer.Wire.Fixed
