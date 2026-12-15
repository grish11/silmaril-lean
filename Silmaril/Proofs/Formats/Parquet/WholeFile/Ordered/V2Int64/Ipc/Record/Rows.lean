module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs
public import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Decode
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Thms
import Silmaril.Semantics.Relational.Table.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Int64 (Cell)
open Parquet.WholeFile.Ordered.V2Int64.Ipc
open Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
open Arrow.RecursiveSchema
open Batch.Rows (readCellWith IndexedColumn projectWith)
open Binary.Rows (index projector)

variable {s : Parquet.WholeFile.Ordered.V2Int64.Schema} (g : Scan.Columns s Cell)

public theorem fields_eq : (schema s).fields = (columns g).map (fun c => field c.declaration) := by
  simp [schema, columns, Function.comp_def]

private theorem width (r : Binary.Rows.Row) (mem : r ∈ (batch g).rows) : r.length = s.width := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  simp [row]

private theorem range_exact {α ε : Type} {xs : List α} {f : Nat → Except ε α} {n : Nat} :
    (List.range n).mapM f = .ok xs ↔ n = xs.length ∧ ∀ i (hi : i < xs.length), f i = .ok xs[i] := by
  rw [List.mapM_eq_ok_iff_forall₂, List.forall₂_iff_get]
  simp only [List.length_range, List.get_eq_getElem, List.getElem_range]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, fun i hi => h i hi hi⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, fun i _ hi => h i hi⟩

private theorem project {depth : Nat} {ps : List (Batch.Semantics.Column Binary.Batch.Payload)}
    (aligned : List.Forall₂ (Recovers depth) (columns g) ps) :
    projectWith index projector depth ⟨g.rowCount, ps⟩ = .ok (batch g) := by
  let rs := (batch g).rows
  let indexed := ps.map (IndexedColumn.ofColumnWith index)
  have len : ps.length = s.width := by simpa [columns] using aligned.length_eq.symm
  have count : rs.length = g.rowCount := (batch_count g).2
  have each (i : Nat) (hi : i < rs.length) :
      indexed.mapM (fun c => readCellWith projector depth c i) = .ok rs[i] := by
    have w := width g _ (List.getElem_mem hi)
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_of_length_eq_of_get (by simp [indexed, len, w])
    intro j hj hr
    have hp : j < ps.length := by simpa [indexed] using hj
    let k : Fin s.width := ⟨j, len ▸ hp⟩
    have hc : j < (columns g).length := aligned.length_eq.symm ▸ hp
    have col := aligned.get hc hp
    simp only [List.get_eq_getElem, columns, List.getElem_ofFn] at col
    obtain ⟨v, read, same⟩ := col i (by simpa [g.length_eq, count] using hi)
    have eq := congrArg (fun xs => xs[i]?) (batch_column g k)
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

private theorem cells_ok {depth : Nat} {fs : List (Arrow.RecursiveSchema.Field Arrow.RecursiveSchema.Binary.Kind)}
    {r : Binary.Rows.Row} (each : List.Forall₂ (fun f v => (Binary.Rows.checkCell depth f v).isSome) fs r) :
    (Binary.Rows.checkCells (Binary.Rows.checkCell depth) fs r).isSome := by
  induction each with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp head
    obtain ⟨_, t⟩ := Option.isSome_iff_exists.mp ih
    simp [Binary.Rows.checkCells, h, t]

private theorem rows_ok {depth : Nat} {fs : List (Arrow.RecursiveSchema.Field Arrow.RecursiveSchema.Binary.Kind)}
    {rs : List Binary.Rows.Row} (each : ∀ r ∈ rs, (Binary.Rows.checkCells (Binary.Rows.checkCell depth) fs r).isSome) (i : Nat) :
    ∃ checked, Binary.Rows.checkRows depth fs i rs = .ok checked := by
  induction rs generalizing i with
  | nil => exact ⟨_, rfl⟩
  | cons r rs ih =>
    obtain ⟨head, h⟩ := Option.isSome_iff_exists.mp (each r (by simp))
    obtain ⟨tail, t⟩ := ih (fun r mem => each r (by simp [mem])) (i + 1)
    simp [Binary.Rows.checkRows, h, t, bind, Except.bind, pure, Except.pure]
    exact ⟨head.down, tail.down⟩

private theorem cell_ok (d : Nat) (f : String × Parquet.FlatColumn.Layout) (v : Option Int64)
    (present : f.2 = .required → v.isSome) :
    (Binary.Rows.checkCell (d + 1) (field f) (v.map Binary.Rows.Value.int64)).isSome := by
  obtain ⟨name, layout⟩ := f
  cases layout <;> cases v <;> first | exact Bool.noConfusion (present rfl) | rfl

private theorem typed_rows (req : RequiredSlots g) {depth : Nat} (deep : s.width > 0 → 0 < depth) :
    ∃ p, Binary.Rows.checkRows depth (schema s).fields 0 (batch g).rows = .ok p := by
  apply rows_ok
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  apply cells_ok
  apply List.forall₂_of_length_eq_of_get (by simp [schema, row])
  intro j hj _
  have bound : j < s.width := by simpa [schema] using hj
  let i : Fin s.width := ⟨j, bound⟩
  have col : g.toRows.map (· i) = g.values i :=
    congrArg (fun c : Scan.Columns s Cell => c.values i) (AlignedColumns.ofRows_toRows g)
  have hv : x i ∈ g.values i := col ▸ List.mem_map_of_mem hx
  simp only [List.get_eq_getElem, schema, row]
  rw [List.getElem_ofFn, List.getElem_ofFn]
  have pos := deep (Nat.zero_lt_of_lt bound)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
  exact cell_ok d (s.kind i) (x i) (fun k => req i k _ hv)

variable {ipc : Binary.Stream.Limits}

public theorem observe (slots : RequiredSlots g) (caps : RecordBounds ipc s.width g.rowCount)
    {input : KBytes} {start : Nat} (f : Batch.Frame ipc (schema s) input start)
    (count : f.header.rowCount = g.rowCount)
    (layouts : List.Forall₂ (LayoutOf f.body) (columns g) f.layout.fields.layouts) :
    Binary.Stream.observer.decode f = .ok (batch g) := by
  have well : ∀ c ∈ columns g, c.slots.length = g.rowCount ∧ c.Required := by
    intro c hc
    refine ⟨?_, ?_⟩ <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    · exact g.length_eq _
    · exact slots j
  obtain ⟨ps, next, dec, aligned⟩ := decode_columns layouts g.rowCount ipc.schema.depth 0
    (fun h => caps.depth (by simpa [columns] using List.length_pos_iff.mpr h)) well
  have physical : Binary.Batch.decode f = .ok ⟨g.rowCount, ps⟩ := by
    unfold Binary.Batch.decode Batch.Semantics.decodeWith
    simp only [count, fields_eq g]
    change (Batch.Semantics.decodeColumnsWith _ _ _ _ _ >>= _) = _
    exact congrArg (fun result => result >>= fun x => pure (⟨g.rowCount, x.1⟩ : Binary.Batch.Observation)) dec
  obtain ⟨_, checked⟩ := typed_rows g slots caps.depth
  simp only [Binary.Stream.observer, Binary.Rows.decode, physical, project g aligned, checked,
    Except.mapError, bind, Except.bind, pure, Except.pure, Except.map]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
