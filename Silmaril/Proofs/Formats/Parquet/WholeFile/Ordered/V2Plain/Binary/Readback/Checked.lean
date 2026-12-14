module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Stream

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Plain (File)
open Parquet.WholeFile.Ordered.V2Plain.Binary (batch schema field row value)
open Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
open Arrow.RecursiveSchema.Writer (equalFields equalFieldFor)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit agrees equalBatch equalCell)

private theorem eqv {α : Type} (xs : List α) (f : α → α → Bool) (same : ∀ x ∈ xs, f x x = true) :
    xs.isEqv xs f = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at same
    simp [List.isEqv, same.1, ih same.2]

variable {s : Scan.Schema String Parquet.WholeFile.Kind} (q : Scan.Projection s) {depth : Nat}

private theorem schema_self (deep : 0 < q.width → 0 < depth) :
    equalFields (equalFieldFor depth) (schema q).fields (schema q).fields = true := by
  have all (fs : List (Arrow.RecursiveSchema.Field Arrow.RecursiveSchema.Binary.Kind))
      (sub : fs ⊆ (schema q).fields) : equalFields (equalFieldFor depth) fs fs = true := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (sub List.mem_cons_self)
      have tail := ih (fun _ h => sub (.tail _ h))
      have pos := deep (Nat.zero_lt_of_lt j.isLt)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
      rw [equalFields, tail, Bool.and_true]
      obtain ⟨_, k⟩ := s.kind (q.index j)
      cases k <;> simp [field, equalFieldFor, equalFields]
  exact all _ (by simp)

private theorem cell_self (k : Parquet.WholeFile.Kind) (x : Option (Parquet.WholeFile.Value k)) (d : Nat) :
    equalCell (d + 1) (x.map (value k)) (x.map (value k)) = true := by
  cases k <;> cases x <;> simp [value, equalCell]
  exact beq_self_eq_true (α := Int32) _

private theorem batch_self (deep : 0 < q.width → 0 < depth) (g : Scan.Columns s Parquet.WholeFile.Value) :
    equalBatch depth (batch q g) (batch q g) = true := by
  simp only [equalBatch, beq_self_eq_true, Bool.true_and]
  apply eqv
  intro r mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  apply eqv
  intro c present
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp present
  have pos := deep (Nat.zero_lt_of_lt j.isLt)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
  exact cell_self _ _ d

variable {limits : Parquet.Int32ByteArrayGroup.Limits} (file : File limits) (q : Scan.Projection file.schema)
  {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

/-- The comparison is depth-limited, even on identical inputs. A
projected position implies positive depth. Empty rows need no fuel. -/
public theorem emit_file (caps : Bounds ipc q file.groups) :
    emit ipc (schema q) (file.groups.map (batch q)) = .ok (wire q file.groups) := by
  obtain ⟨trace, read, fields, _, batches, _⟩ := read_file file q caps
  have same : agrees ipc.schema.depth (schema q) (file.groups.map (batch q)) trace = true := by
    simp only [agrees, fields, batches, schema_self q caps.depth, Bool.true_and]
    apply eqv
    intro b mem
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp mem
    exact batch_self q caps.depth g
  simp [emit, serialize_file file q caps, read, same, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback
