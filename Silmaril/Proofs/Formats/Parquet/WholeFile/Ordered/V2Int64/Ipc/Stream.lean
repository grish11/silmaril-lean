module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Schema
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc

open Silmaril.Formats Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64 (Cell)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc
open Arrow.RecursiveSchema
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit serialize agrees equalBatch equalCell serializeBatch)
open Arrow.RecursiveSchema.Writer (equalFields equalFieldFor)
open Arrow.RecursiveSchema.Stream (pollWith drainWith readTraceWith)
open Arrow.RecursiveSchema.Stream.Writer (assemble writeRecordsWith)
open Arrow.StreamWriter (Window eos)

variable {ipc : Binary.Stream.Limits} {s : Parquet.WholeFile.Ordered.V2Int64.Schema}

public theorem serialize_after_schema (caps : SchemaBounds ipc s) (groups : List (Scan.Columns s Cell))
    (room : groups.length ≤ ipc.schema.ipc.batches) :
    serialize ipc (schema s) (groups.map batch) =
      ((writeRecordsWith (serializeBatch ipc (schema s)) 0 (groups.map batch)).mapError
        (fun (i, e) => .batch i e)).map (assemble (header s)) := by
  simp only [serialize, List.length_map, Nat.not_lt.mpr room, ↓reduceIte, serialize_schema s caps,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  cases writeRecordsWith (serializeBatch ipc (schema s)) 0 (groups.map batch) <;> rfl

private theorem eqv {α : Type} (xs : List α) (f : α → α → Bool) (same : ∀ x ∈ xs, f x x = true) :
    xs.isEqv xs f = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at same
    simp [List.isEqv, same.1, ih same.2]

public theorem agrees_of_exact {depth : Nat} (deep : 0 < s.width → 0 < depth)
    (groups : List (Scan.Columns s Cell)) (trace : Binary.Stream.Trace)
    (fields : trace.schema = schema s) (cuts : trace.batches.map (·.observed) = groups.map batch) :
    agrees depth (schema s) (groups.map batch) trace = true := by
  have all (fs : List (Field Binary.Kind)) (sub : fs ⊆ (schema s).fields) :
      equalFields (equalFieldFor depth) fs fs = true := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (sub List.mem_cons_self)
      have tail := ih (fun _ h => sub (.tail _ h))
      have pos := deep (Nat.zero_lt_of_lt i.isLt)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
      rw [equalFields, tail, Bool.and_true]
      simp [field, equalFieldFor, equalFields]
  simp only [agrees, fields, cuts, all (schema s).fields (by simp), Bool.true_and]
  apply eqv
  intro b mem
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp mem
  simp only [equalBatch, beq_self_eq_true, Bool.true_and]
  apply eqv
  intro r hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
  apply eqv
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  have pos := deep (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
  cases x i <;> simp [equalCell]

/-- Even at zero batch fuel the strict reader must check the terminal
envelope and exhaust the stream. -/
public theorem emit_empty (caps : SchemaBounds ipc s) :
    emit ipc (schema s) [] = .ok (header s ++ eos) := by
  let bytes := header s ++ eos
  let start := (header s).len
  obtain ⟨opened, len, aligned⟩ := open_schema s caps eos rfl
  rw [← len] at opened
  have wf := readFrameFor_source opened
  have last : start + 8 = bytes.len := rfl
  have w : Window eos bytes start := .right _ .self
  have env := w.readEnvelope_at aligned rfl (Arrow.StreamWriter.read_eos ipc.schema.ipc)
  have stop (fuel) : pollWith Binary.Stream.observer ipc (schema s) bytes wf 0 start fuel =
      .stop (.eos 0 start) := by
    unfold pollWith
    split <;> simp_all
  have done (fuel) : drainWith Binary.Stream.observer ipc (schema s) bytes wf fuel 0 start [] =
      ([], .eos 0 start) := by cases fuel <;> simp [drainWith, stop]
  let trace : Binary.Stream.Trace := ⟨schema s, start, [], .eos 0 start⟩
  have pull : readTraceWith Binary.Stream.observer ipc bytes = .ok trace := by
    unfold readTraceWith
    split
    · rename_i e bad
      rw [opened] at bad; contradiction
    · rename_i k offset success
      cases Except.ok.inj (opened.symm.trans success)
      rw [done]
  have read : Binary.Stream.read ipc bytes = .ok trace := by
    change Stream.readWith Binary.Stream.observer ipc bytes = _
    simp only [Stream.readWith, pull, Except.mapError, bind, Except.bind, trace, pure, Except.pure]
  have same : agrees ipc.schema.depth (schema s) [] trace = true := agrees_of_exact caps.depth [] trace rfl rfl
  have written : serialize ipc (schema s) [] = .ok bytes := serialize_after_schema caps [] (Nat.zero_le _)
  simp only [emit, written, read, same, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc
