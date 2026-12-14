module

public import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Decode
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Metadata
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Plain (File)
open Parquet.WholeFile.Ordered.V2Plain.Binary (batch field schema row batch_column batch_count required)
open Parquet.WholeFile.Ordered.V2Plain.Binary.Writer (Column columns RecordBounds)
open Arrow.RecursiveSchema
open Batch.Rows (readCellWith IndexedColumn projectWith)
open Binary.Rows (index projector)

variable {s : Scan.Schema String Parquet.WholeFile.Kind} (q : Scan.Projection s)
  (g : Scan.Columns s Parquet.WholeFile.Value)

public theorem fields_eq : (schema q).fields = (columns q g).map (fun c => field c.declaration) := by
  simp [schema, columns, Function.comp_def]

private theorem width (r : Binary.Rows.Row) (mem : r ∈ (batch q g).rows) : r.length = q.width := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  simp [row]

private theorem project {depth : Nat} {ps : List (Batch.Semantics.Column Binary.Batch.Payload)}
    (aligned : List.Forall₂ (Recovers depth) (columns q g) ps) :
    projectWith index projector depth ⟨g.rowCount, ps⟩ = .ok (batch q g) := by
  let rs := (batch q g).rows
  let indexed := ps.map (IndexedColumn.ofColumnWith index)
  have len : ps.length = q.width := by simpa [columns] using aligned.length_eq.symm
  have count : rs.length = g.rowCount := (batch_count q g).2
  have each (i : Nat) (hi : i < rs.length) :
      indexed.mapM (fun c => readCellWith projector depth c i) = .ok rs[i] := by
    have w := width q g _ (List.getElem_mem hi)
    apply mapM_exact.mpr
    apply List.forall₂_of_length_eq_of_get (by simp [indexed, len, w])
    intro j hj hr
    have hp : j < ps.length := by simpa [indexed] using hj
    let k : Fin q.width := ⟨j, len ▸ hp⟩
    have hc : j < (columns q g).length := aligned.length_eq.symm ▸ hp
    have col := aligned.get hc hp
    simp only [List.get_eq_getElem, columns, List.getElem_ofFn] at col
    obtain ⟨v, read, same⟩ := col i (by simpa [g.length_eq, count] using hi)
    have eq := congrArg (fun xs => xs[i]?) (batch_column q g k)
    change (rs.map (·[j]?))[i]? = _ at eq
    rw [List.getElem?_map, List.getElem?_eq_getElem hi] at eq
    have present : rs[i][j]? = some v := Option.some.inj (eq.trans same)
    have value := (List.getElem?_eq_some_iff.mp present).2
    simpa [indexed, ← value] using read
  have all := range_exact.mpr ⟨count.symm, fun i h =>
    show ((indexed.mapM fun c => readCellWith projector depth c i).mapError (Batch.Rows.Error.row i)) = .ok rs[i] by
      rw [each i h]; rfl⟩
  unfold projectWith
  dsimp only [indexed] at all ⊢
  rw [all]
  rfl

private theorem empty_rows (rs : List Binary.Rows.Row) (empty : ∀ r ∈ rs, r = []) (j : Nat) :
    ∃ p, Binary.Rows.checkRows 0 [] j rs = .ok p := by
  induction rs generalizing j with
  | nil => exact ⟨_, rfl⟩
  | cons r rs ih =>
    rw [List.forall_mem_cons] at empty
    obtain ⟨_, next⟩ := ih empty.2 (j + 1)
    rw [empty.1]
    simp only [Binary.Rows.checkRows, Binary.Rows.checkCells, next, bind, Except.bind, pure, Except.pure]
    simpa using empty.2

variable {limits : Parquet.Int32ByteArrayGroup.Limits} (file : File limits) (q : Scan.Projection file.schema)
  (g : Scan.Columns file.schema Parquet.WholeFile.Value) {ipc : Binary.Stream.Limits}

public theorem observe (mem : g ∈ file.groups) (caps : RecordBounds ipc g.rowCount (columns q g))
    {input : KBytes} {start : Nat} (f : Batch.Frame ipc (schema q) input start)
    (count : f.header.rowCount = g.rowCount)
    (layouts : List.Forall₂ (LayoutOf f.body) (columns q g) f.layout.fields.layouts) :
    Binary.Stream.observer.decode f = .ok (batch q g) := by
  have well : ∀ c ∈ columns q g, c.slots.length = g.rowCount ∧ Required c ∧ c.dataSize < 2^31 := by
    intro c hc
    refine ⟨?_, ?_, caps.offsets c hc⟩ <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    · exact g.length_eq _
    · exact required file g mem (q.index j)
  obtain ⟨ps, next, dec, aligned⟩ := decode_columns layouts g.rowCount ipc.schema.depth 0
    (fun h => caps.depth (List.length_pos_iff.mpr h)) well
  have physical : Binary.Batch.decode f = .ok ⟨g.rowCount, ps⟩ := by
    unfold Binary.Batch.decode Batch.Semantics.decodeWith
    simp only [count, fields_eq q g]
    change (Batch.Semantics.decodeColumnsWith _ _ _ _ _ >>= _) = _
    exact congrArg (fun result => result >>= fun x => pure (⟨g.rowCount, x.1⟩ : Binary.Batch.Observation)) dec
  have check : ∃ p, Binary.Rows.checkRows ipc.schema.depth (schema q).fields 0 (batch q g).rows = .ok p := by
    cases hDepth : ipc.schema.depth with
    | zero =>
      have zero : q.width = 0 := by have := caps.depth; simp [hDepth, columns] at this; omega
      rw [show (schema q).fields = [] from List.length_eq_zero_iff.mp (by simp [schema, zero])]
      exact empty_rows _ (fun r h => List.length_eq_zero_iff.mp ((width q g r h).trans zero)) 0
    | succ d => exact Parquet.WholeFile.Ordered.V2Plain.Binary.checkRows file q g mem d
  obtain ⟨_, checked⟩ := check
  simp only [Binary.Stream.observer, Binary.Rows.decode, physical, project q g aligned, checked,
    Except.mapError, bind, Except.bind, pure, Except.pure, Except.map]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback
