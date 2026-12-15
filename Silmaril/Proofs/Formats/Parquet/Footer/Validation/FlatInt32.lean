module

public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import Silmaril.Formats.Parquet.Footer.Thms
import all Silmaril.Formats.Parquet.Footer.Validation.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.Footer.Validation.FlatInt32

open Silmaril.Formats.Parquet.Footer
open ListNames

private theorem span_of_interval {start : Nat} {offset size : Int} (h : DataInterval start offset size) :
    checkDataSpan start offset size = some ⟨offset.toNat, (offset + size).toNat⟩ :=
  ite_eq_left h

private theorem optional_ok {start : Nat} {offset size : Option Int} (error : ValidationError)
    (h : OptionalInterval start offset size) :
    validateColumn.checkOptionalSpan start error offset size = .ok () := by
  cases offset <;> cases size <;> try contradiction
  · rfl
  · simp [validateColumn.checkOptionalSpan, span_of_interval h, pure, Except.pure]

private theorem column_ok {start : Nat} {c : ColumnChunk} (h : ColumnBounds start c) :
    validateColumn start c = .ok () := by
  let m := c.metadata
  let lo := m.dictionaryPageOffset.getD m.dataPageOffset
  let hi := lo + m.totalCompressedSize
  obtain ⟨values, size, interval, data, index, oi, ci, bloom⟩ := h
  have span := span_of_interval interval
  have stop : (hi.toNat : Int) = hi := (checkDataSpan_some_iff.mp span).2.1
  have dataOk : ¬ (m.dataPageOffset < lo ∨ hi ≤ m.dataPageOffset) := by
    change lo ≤ m.dataPageOffset ∧ m.dataPageOffset < hi at data
    omega
  have indexOk : m.indexPageOffset.any (fun x => x < lo || hi ≤ x) = false := by
    cases pos : m.indexPageOffset with
    | none => rfl
    | some x =>
      have bounds : lo ≤ x ∧ x < hi := index x pos
      simp [Int.not_lt.mpr bounds.1, Int.not_le.mpr bounds.2]
  dsimp only [m, lo, hi] at dataOk indexOk stop
  simp only [validateColumn, Int.not_lt.mpr values, Int.not_lt.mpr size, span, stop, Bool.or_eq_true,
    decide_eq_true_eq, false_or, dataOk, indexOk, Bool.false_eq_true, ↓reduceIte,
    optional_ok _ oi, optional_ok _ ci, bind, Except.bind]
  cases a : c.metadata.bloomFilterOffset <;> cases z : c.metadata.bloomFilterLength <;>
    simp only [a, z] at bloom ⊢ <;> exact optional_ok _ bloom

private def project (path : List (Nat × String)) (physical : PhysicalType) :=
  (path.map Prod.snd, physical)

variable {types : List String → FlatType}

private def field (types : List String → FlatType) (leaf : SchemaElement) :=
  ([leaf.name], (types [leaf.name]).physical)

/-- The only open group is the root. Its remaining count tracks the
unvisited leaves, whose names are disjoint from the names already seen. -/
private theorem flat_loop {depth : Nat} (depthFits : 1 < depth) (leaves : List SchemaElement)
    (distinct : (leaves.map (·.name)).Nodup)
    (valid : ∀ leaf ∈ leaves, leaf.physicalType = some (types [leaf.name]).physical ∧
      leaf.numChildren.getD 0 = 0 ∧ (leaf.repetition = some .required ∨ leaf.repetition = some .optional))
    (ordinal : Nat) (seen : List String) (acc : List (List String × PhysicalType))
    (fresh : ∀ leaf ∈ leaves, leaf.name ∉ seen) :
    listGo project depth leaves ordinal [⟨[], leaves.length, seen⟩] acc =
      .ok (acc.reverse ++ leaves.map (field types)) := by
  induction leaves generalizing ordinal seen acc with
  | nil => simp [listGo, pure, Except.pure]
  | cons l ls ih =>
    obtain ⟨physical, children, rep⟩ := valid l (by simp)
    have named := fresh l (by simp)
    have present : l.repetition.isNone = false := by rcases rep with h | h <;> simp [h]
    obtain ⟨unique, rest⟩ := List.nodup_cons.mp distinct
    have newNames : ∀ leaf ∈ ls, leaf.name ∉ l.name :: seen := by
      intro leaf mem
      simp only [List.mem_cons, not_or]
      exact ⟨fun eq => unique (List.mem_map.mpr ⟨leaf, mem, eq⟩), fresh leaf (by simp [mem])⟩
    have next := ih rest (fun leaf mem => valid leaf (by simp [mem])) (ordinal + 1)
      (l.name :: seen) (field types l :: acc) newNames
    have notFixedLen : ((types [l.name]).physical == PhysicalType.fixedLenByteArray) = false := by
      cases types [l.name] <;> rfl
    rw [listGo.eq_def]
    simp [named, present, Nat.not_le.mpr depthFits, physical, children, notFixedLen, project, field] at next ⊢
    exact next

theorem schemaLeaves_flat_typed {depth : Nat} {schema : List SchemaElement}
    (flat : FlatTypedSchema types schema) (depthFits : 1 < depth) :
    schemaLeaves depth schema = .ok (schema.tail.map (fun l => ([l.name], (types [l.name]).physical))) := by
  obtain ⟨root, leaves, rfl, physical, size, rep, arity, nonempty, distinct, valid⟩ := flat
  have loop := flat_loop depthFits leaves distinct valid 1 [] [] (by simp)
  unfold project field at loop
  unfold schemaLeaves
  rw [schemaLeavesWith_eq]
  have count : leaves ≠ [] := by intro eq; simp [eq] at nonempty
  have depthPos : depth ≠ 0 := by omega
  rcases rep with h | h <;>
    simpa [schemaLeavesWithList, physical, size, arity, h, count, depthPos] using loop

private theorem ok_bind {α β : Type} (x : α) (f : α → Except ValidationError β) :
    (Except.ok x >>= f) = f x := rfl

private theorem columns_ok {start : Nat} (cols : List ColumnChunk) (valid : ∀ c ∈ cols, ColumnBounds start c) :
    (forIn cols () fun c _ => do
      validateColumn start c
      pure (ForInStep.yield ())) = .ok () := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    rw [List.forIn_cons]
    simp only [column_ok (valid c (by simp)), ok_bind, pure, Except.pure]
    exact ih (fun _ mem => valid _ (List.mem_cons_of_mem _ mem))

private theorem groups_ok (gs : List RowGroup) (n : Int)
    (step : RowGroup → Int → Except ValidationError (ForInStep Int))
    (ok : ∀ g ∈ gs, ∀ k, step g k = .ok (.yield (k + g.numRows))) :
    forIn gs n step = .ok (n + (gs.map (·.numRows)).sum) := by
  induction gs generalizing n with
  | nil => simp [pure, Except.pure]
  | cons g gs ih =>
    rw [List.forIn_cons, ok g (by simp), ok_bind]
    simpa [Int.add_assoc] using ih (n + g.numRows) (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))

theorem validate_flat_typed {start depth : Nat} {metadata : Metadata} (valid : FlatTypedValid types start depth metadata) :
    validate start depth metadata = .ok () := by
  have version : ¬ (metadata.version ≠ 1 ∧ metadata.version ≠ 2) := by have := valid.version; omega
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq, version, ↓reduceIte,
    schemaLeaves_flat_typed valid.schema valid.depthFits, ok_bind]
  rw [groups_ok]
  · simp [ok_bind, ← valid.rows, pure, Except.pure]
  · intro g mem k
    obtain ⟨rows, size, paths, cols⟩ := valid.groups g mem
    simp only [Int.not_lt.mpr rows, Int.not_lt.mpr size, paths, ne_eq, not_true_eq_false, ↓reduceIte,
      columns_ok _ cols, ok_bind]
    rfl

end Silmaril.Proofs.Formats.Parquet.Footer.Validation.FlatInt32
