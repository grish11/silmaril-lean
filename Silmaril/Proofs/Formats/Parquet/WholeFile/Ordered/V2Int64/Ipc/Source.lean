module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.FlatPage.Defs
import Silmaril.Semantics.Relational.Table.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc
open Arrow.RecursiveSchema.Binary.Rows (Value)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit emit_wire)

variable {s : Schema} {l : Limits}

public theorem batch_column (g : Scan.Columns s Cell) (i : Fin s.width) :
    (batch g).rows.map (·[i.val]?) = (g.values i).map (fun v => some (v.map Value.int64)) := by
  have h : g.toRows.map (· i) = g.values i :=
    congrArg (fun c : Scan.Columns s Cell => c.values i) (AlignedColumns.ofRows_toRows g)
  rw [← h]
  simp [batch, row, Function.comp_def]

/-- Required V2 masks contain only true, independently of the delta stream. -/
public theorem required (f : Compatible.File l) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (req : (f.schema.kind i).2 = .required)
    (v : Option Int64) (hv : v ∈ g.values i) : v.isSome := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mem
  have group := f.ordered.get (f.ordered.length_eq.symm ▸ hn) hn
  obtain ⟨_, _, chunk⟩ := group.2.2 i
  obtain ⟨_, _, _, slots, eq⟩ := chunk.pages
  erw [eq] at hv
  obtain ⟨xs, page, hx⟩ := List.mem_flatten.mp hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem page
  obtain ⟨_, ⟨_, _, _, _, _, layout, mask, _⟩, _⟩ := (slots.get (slots.length_eq.symm ▸ hj) hj).1
  rw [req] at layout
  change some FlatPage.Layout.required = _ at layout
  cases Option.some.inj layout
  have present := List.mem_map_of_mem (f := Option.isSome) hx
  erw [mask.2] at present
  exact (List.mem_replicate.mp present).2

public theorem convert_eq (f : Compatible.File l) (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    convert l ipc f.schema f.bytes =
      (emit ipc (schema f.schema) (f.groups.map batch)).mapError Failure.writer := by
  rw [convert, f.readAll_eos.1]

public theorem readback (f : Compatible.File l) {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {bytes : KBytes}
    (written : convert l ipc f.schema f.bytes = .ok bytes) :
    ∃ trace offset, Arrow.RecursiveSchema.Binary.Stream.read ipc bytes = .ok trace ∧
      Arrow.RecursiveSchema.Binary.Stream.TraceWire ipc bytes trace ∧ trace.schema = schema f.schema ∧
      trace.batches.map (·.observed) = f.groups.map batch ∧
      trace.batches.map (·.observed.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      trace.batches.flatMap (·.observed.rows) = f.denote.rows.map row ∧
      trace.terminal = .eos f.groups.length offset ∧ offset + 8 = bytes.len := by
  rw [convert_eq] at written
  have h : emit ipc (schema f.schema) (f.groups.map batch) = .ok bytes := by
    cases e : emit ipc (schema f.schema) (f.groups.map batch) <;> simp_all [Except.mapError]
  obtain ⟨trace, offset, read, valid, fields, groups, eos, _, size⟩ := (emit_wire h).2.result
  refine ⟨trace, offset, read, valid, fields, groups, ?_, ?_, by simpa using eos, size⟩
  · rw [← f.counts.1]
    simpa [Function.comp_def, batch] using congrArg (List.map (·.rowCount)) groups
  · change (trace.batches.map (fun b => b.observed.rows)).flatten =
      (f.groups.map AlignedColumns.toRows).flatten.map row
    have observations := congrArg (List.map (·.rows)) groups
    rw [List.map_flatten, List.map_map]
    simp only [List.map_map] at observations
    exact congrArg List.flatten observations

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc
