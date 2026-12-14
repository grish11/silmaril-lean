module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.Thms
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Defs
import Silmaril.Semantics.Relational.Table.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile (Kind Value)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary
open Arrow.RecursiveSchema.Binary hiding Kind

variable {s : Scan.Schema String Kind} {limits : Int32ByteArrayGroup.Limits}

private theorem column_rows (g : Scan.Columns s Value) (i : Fin s.width) :
    g.toRows.map (· i) = g.values i :=
  congrArg (fun c : Scan.Columns s Value => c.values i) (AlignedColumns.ofRows_toRows g)

theorem batch_column (q : Scan.Projection s) (g : Scan.Columns s Value) (j : Fin q.width) :
    (batch q g).rows.map (·[j.val]?) =
      (g.values (q.index j)).map (fun v => some (v.map (value (s.kind (q.index j)).2))) := by
  rw [← column_rows]
  simp [batch, row, List.map_map, Function.comp_def]

private theorem page_present {bytes : Bytes} {f : Page.Frame} {k : Kind} {xs : List (Option (Value k))}
    (p : PageSlots limits bytes f k xs) (req : k.layout = .required) : xs.all Option.isSome := by
  cases k <;> obtain ⟨_, facts⟩ := p.1.facts <;> exact (facts.required req).2.2

private theorem required (file : File limits) (g : Scan.Columns file.schema Value) (mem : g ∈ file.groups)
    (i : Fin file.schema.width) (req : (file.schema.kind i).2.layout = .required)
    (v : Option (Value (file.schema.kind i).2)) (hv : v ∈ g.values i) : v.isSome := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mem
  have group := file.ordered.get (file.ordered.length_eq.symm ▸ hn) hn
  obtain ⟨_, _, _, _, _, _, _, _, _, slots, eq⟩ := group.2 i
  erw [eq] at hv
  obtain ⟨xs, page, hx⟩ := List.mem_flatten.mp hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem page
  exact List.all_eq_true.mp (page_present (slots.get (slots.length_eq.symm ▸ hj) hj) req) v hx

private theorem cell_ok (depth : Nat) (f : String × Kind) (v : Option (Value f.2))
    (present : f.2.layout = .required → v.isSome) :
    (Rows.checkCell (depth + 1) (field f) (v.map (value f.2))).isSome := by
  obtain ⟨_, k⟩ := f
  cases k <;> rename_i l <;> cases l <;> cases v <;> first
    | exact Bool.noConfusion (present rfl)
    | rfl

private theorem cells_ok {depth : Nat} {fs : List (Arrow.RecursiveSchema.Field Arrow.RecursiveSchema.Binary.Kind)}
    {r : Rows.Row} (each : List.Forall₂ (fun f v => (Rows.checkCell depth f v).isSome) fs r) :
    (Rows.checkCells (Rows.checkCell depth) fs r).isSome := by
  induction each with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp head
    obtain ⟨_, t⟩ := Option.isSome_iff_exists.mp ih
    simp [Rows.checkCells, h, t]

private theorem rows_ok {depth : Nat} {fs : List (Arrow.RecursiveSchema.Field Arrow.RecursiveSchema.Binary.Kind)}
    {rs : List Rows.Row} (each : ∀ r ∈ rs, (Rows.checkCells (Rows.checkCell depth) fs r).isSome) (i : Nat) :
    ∃ checked, Rows.checkRows depth fs i rs = .ok checked := by
  induction rs generalizing i with
  | nil => exact ⟨_, rfl⟩
  | cons r rs ih =>
    obtain ⟨head, h⟩ := Option.isSome_iff_exists.mp (each r (by simp))
    obtain ⟨tail, t⟩ := ih (fun r mem => each r (by simp [mem])) (i + 1)
    simp [Rows.checkRows, h, t, bind, Except.bind, pure, Except.pure]
    exact ⟨head.down, tail.down⟩

theorem checkRows (file : File limits) (q : Scan.Projection file.schema)
    (g : Scan.Columns file.schema Value) (mem : g ∈ file.groups) (depth : Nat) :
    ∃ checked, Rows.checkRows (depth + 1) (schema q).fields 0 (batch q g).rows = .ok checked := by
  apply rows_ok
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  apply cells_ok
  apply List.forall₂_of_length_eq_of_get (by simp [schema, row])
  intro j hj _
  have bound : j < q.width := by simpa [schema] using hj
  let i := q.index ⟨j, bound⟩
  have hv : x i ∈ g.values i := by
    rw [← column_rows]
    exact List.mem_map_of_mem hx
  have h := cell_ok depth (file.schema.kind i) (x i) (fun req => required file g mem i req (x i) hv)
  simp only [List.get_eq_getElem, schema, row]
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact h

theorem emit_readback (file : File limits) (fits : file.ReaderFits) (q : Scan.Projection file.schema)
    {ipc : Stream.Limits} {wire : KBytes}
    (written : Stream.Writer.emit ipc (schema q) (file.groups.map (batch q)) = .ok wire) :
    WholeFile.Ordered.readFile limits file.bytes = .ok file.denote ∧
      ∃ trace offset, Stream.read ipc wire = .ok trace ∧ Stream.TraceWire ipc wire trace ∧
        trace.schema = schema q ∧ trace.batches.map (·.observed) = file.groups.map (batch q) ∧
        trace.batches.flatMap (·.observed.rows) = file.denote.rows.map (row q) ∧
        trace.terminal = .eos file.groups.length offset ∧ offset + 8 = wire.len := by
  obtain ⟨trace, offset, read, valid, fields, groups, eos, _, size⟩ :=
    (Stream.Writer.emit_wire written).2.result
  refine ⟨file.readFile_complete fits, trace, offset, read, valid, fields, groups, ?_, by simpa using eos, size⟩
  change (trace.batches.map (fun b => b.observed.rows)).flatten =
    (file.groups.map AlignedColumns.toRows).flatten.map (row q)
  have observations := congrArg (List.map (fun b : Rows.Observation => b.rows)) groups
  rw [List.map_flatten, List.map_map]
  simp only [List.map_map] at observations
  exact congrArg List.flatten observations

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary
