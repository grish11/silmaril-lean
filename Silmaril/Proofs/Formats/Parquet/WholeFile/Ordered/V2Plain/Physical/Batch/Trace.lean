module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch

open Silmaril.Formats.Parquet.RecursiveSchema
open Tree.Physical.Rows (cells Value Row Payload)
open Tree.Rows.Projection
open ListPath.Rows (Atom)

variable {widths : Array Nat} {depth : Nat} {ls : List (Repeated.Leaf Tree.Physical.Kind)}
  {before after : Traces Payload}

/-- Keep the outer option from row indexing, so a missing cell cannot
be mistaken for a null. -/
private def column (acc : Traces Payload) (i : Nat) : List (Option (Option Value)) :=
  (acc[i]?.getD []).map fun a => some (a.word.map Value.leaf)

private theorem leaf_step {l : Repeated.Leaf Tree.Physical.Kind} {i : Nat} {v : Option Value}
    (h : cellFor cells emit widths depth {} (.leaf l) i v before = some after) :
    ∃ a : Atom Payload, emit before i a = some after ∧ a.word.map Value.leaf = v := by
  cases depth with
  | zero => simp [cellFor] at h
  | succ d =>
    cases v with
    | none =>
      simp only [cellFor] at h
      split at h
      · exact ⟨_, h, rfl⟩
      · contradiction
    | some v =>
      simp only [cellFor, bind, Option.bind_eq_some_iff] at h
      obtain ⟨word, written, push⟩ := h
      cases v <;> simp [cells] at written
      obtain ⟨_, rfl⟩ := written
      exact ⟨_, push, rfl⟩

private theorem emit_column {i : Nat} {a : Atom Payload} (h : emit before i a = some after) (j : Nat) :
    column after j = if i = j then some (a.word.map Value.leaf) :: column before j else column before j := by
  unfold emit at h
  split at h
  · rename_i bound
    cases Option.some.inj h
    by_cases same : i = j
    · subst j
      simp [column, Array.getElem?_modify, Array.getElem?_eq_getElem bound]
    · simp [column, Array.getElem?_modify, same]
  · contradiction

private theorem fields_column {row : Row} {start : Nat}
    (single : ∀ l ∈ ls, Tree.Occurrences.width widths (.leaf l) = 1)
    (h : fields (cellFor cells emit widths depth {}) widths (ls.map .leaf) row start before = some after) :
    (∀ j < start, column after j = column before j) ∧
      ∀ i < ls.length, column after (start + i) = row[i]? :: column before (start + i) := by
  induction ls generalizing row start before with
  | nil =>
    cases row <;> simp [fields] at h
    subst after
    simp
  | cons l ls ih =>
    cases row with
    | nil => simp [fields] at h
    | cons v row =>
      rw [List.forall_mem_cons] at single
      simp only [List.map_cons, fields, single.1, bind, Option.bind_eq_some_iff] at h
      obtain ⟨mid, step, rest⟩ := h
      obtain ⟨a, pushed, value⟩ := leaf_step step
      obtain ⟨prior, next⟩ := ih single.2 rest
      constructor
      · intro j hj
        rw [prior j (by omega), emit_column pushed, ite_eq_right (by omega)]
      · intro i hi
        cases i with
        | zero => simp [prior start (by omega), emit_column pushed, value]
        | succ i =>
          have hi' : i < ls.length := by simpa using hi
          rw [show start + (i + 1) = start + 1 + i by omega, next i hi', emit_column pushed, ite_eq_right (by omega)]
          rfl

private theorem fold_column {rows : List Row} {i : Nat} (index : i < ls.length)
    (single : ∀ l ∈ ls, Tree.Occurrences.width widths (.leaf l) = 1)
    (h : foldFor cells emit widths depth (ls.map .leaf) rows before = some after) :
    column after i = (rows.map (·[i]?)).reverse ++ column before i := by
  induction rows generalizing before with
  | nil => cases Option.some.inj h; rfl
  | cons row rows ih =>
    unfold foldFor at h
    rw [List.foldlM_cons] at h
    obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp h
    have head := (fields_column single step).2 i index
    simp only [Nat.zero_add] at head
    rw [ih rest, head]
    simp

public theorem trace_column {rows : List Row} {i : Nat} {atoms : List (Atom Payload)}
    (single : ∀ l ∈ ls, Tree.Occurrences.width widths (.leaf l) = 1)
    (trace : traceFor cells widths ls.length depth (ls.map .leaf) rows = some after)
    (index : i < ls.length) (atColumn : after[i]? = some atoms) :
    rows.map (·[i]?) = atoms.map (fun a => some (a.word.map Value.leaf)) := by
  obtain ⟨acc, fold, done⟩ := Option.bind_eq_some_iff.mp trace
  cases Option.some.inj done
  have h := fold_column index single fold
  rw [Array.getElem?_map] at atColumn
  obtain ⟨rev, found, rfl⟩ := Option.map_eq_some_iff.mp atColumn
  simpa [column, found, index, List.map_reverse] using (congrArg List.reverse h).symm

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch
