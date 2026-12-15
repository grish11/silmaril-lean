module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Bounds
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc

open Silmaril.Formats Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary (RequiredSlots)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback (emit_groups)
open Arrow.RecursiveSchema.Binary hiding Schema

variable {ipc : Stream.Limits} {s : Schema} {gs : List (Scan.Columns s Cell)}

public theorem emit (h : Bounds ipc gs)
    (required : ∀ g ∈ gs, RequiredSlots (allFields s) (columns g)) :
    Stream.Writer.emit ipc (schema s) (gs.map batch) = .ok (wire gs) := by
  have present : ∀ c ∈ gs.map columns, RequiredSlots (allFields s) c := by
    intro _ mem
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
    exact required g hg
  have written := emit_groups (allFields s) present (bounds h)
  rw [List.map_map] at written
  exact written

public theorem convert_file {l : Limits} {r : Root} (f : File l r) (h : Bounds ipc f.groups) :
    let bytes := wire f.groups
    convert l ipc f.schema f.bytes = .ok bytes ∧
      Stream.Writer.Construction ipc (schema f.schema) (f.groups.map batch) bytes ∧
      ∃ t offset, Stream.read ipc bytes = .ok t ∧ Stream.TraceWire ipc bytes t ∧
        t.schema = schema f.schema ∧ t.batches.map (·.observed) = f.groups.map batch ∧
        t.batches.map (·.observed.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
        t.batches.flatMap (·.observed.rows) = f.denote.rows.map row ∧
        t.terminal = .eos f.groups.length offset ∧ offset + 8 = bytes.len := by
  have written := emit h (fun g mem i => f.required g mem i)
  obtain ⟨construction, readback⟩ := Stream.Writer.emit_wire written
  obtain ⟨t, offset, read, valid, fields, batches, eos, _, size⟩ := readback.result
  refine ⟨?_, construction, t, offset, read, valid, fields, batches, ?_, ?_, by simpa using eos, size⟩
  · unfold convert
    rw [f.readAll_eos.1]
    exact congrArg (Except.mapError Failure.writer) written
  · rw [← f.counts.1]
    have cuts := congrArg (List.map (fun b : Rows.Observation => b.rowCount)) batches
    simp only [List.map_map] at cuts
    exact cuts
  · change (t.batches.map (fun b => b.observed.rows)).flatten =
      (f.groups.map AlignedColumns.toRows).flatten.map row
    rw [List.map_flatten, List.map_map]
    have rows := congrArg (List.map (fun b : Rows.Observation => b.rows)) batches
    simp only [List.map_map] at rows
    exact congrArg List.flatten rows

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc
