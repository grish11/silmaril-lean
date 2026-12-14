module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Binary

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.WholeFile
open Ordered.Codec.V2Plain
open Silmaril.Relational
open Ordered.V2Plain.Binary (schema batch row)
open Ordered.V2Plain.Binary.Writer (Bounds wire)
open Arrow.RecursiveSchema.Binary.Stream (read TraceWire)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback)

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits) (q : Scan.Projection file.schema)
  {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

public theorem emit_ipc (caps : Bounds ipc q file.groups) :
    emit ipc (schema q) (file.groups.map (batch q)) = .ok (wire q file.groups) :=
  Ordered.V2Plain.Binary.Readback.emit_groups q (fun g mem j => file.required g mem (q.index j)) caps

public theorem readGroups_emit (caps : Bounds ipc q file.groups) :
    let bytes := wire q file.groups
    ∃ (c : Ordered.Checked) (eq : file.schema = c.schema) (gs : List (Scan.Columns c.schema Value)),
      let request : Scan.Projection c.schema := eq ▸ q
      Ordered.openFile limits file.bytes = .ok c ∧
      (List.range c.snapshot.groupCount).mapM (Ordered.Codec.readGroup c limits) = .ok gs ∧
      gs = (eq ▸ file.groups) ∧
      emit ipc (schema request) (gs.map (batch request)) = .ok bytes ∧
      Readback ipc (schema q) (file.groups.map (batch q)) bytes := by
  have emitted := emit_ipc file q caps
  obtain ⟨c, eq, opened, groups⟩ := file.readGroups_complete
  cases file
  dsimp only at eq
  cases eq
  exact ⟨c, rfl, _, opened, groups, rfl, emitted, (Arrow.RecursiveSchema.Binary.Stream.Writer.emit_wire emitted).2⟩

public theorem readFile_ipc (caps : Bounds ipc q file.groups) :
    let bytes := wire q file.groups
    Ordered.Codec.readFile limits file.bytes = .ok file.denote ∧
    ∃ trace offset, read ipc bytes = .ok trace ∧ TraceWire ipc bytes trace ∧
      trace.schema = schema q ∧ trace.batches.map (·.observed) = file.groups.map (batch q) ∧
      trace.batches.flatMap (·.observed.rows) = file.denote.rows.map (row q) ∧
      trace.terminal = .eos file.groups.length offset ∧ offset + 8 = bytes.len := by
  obtain ⟨_, _, _, _, _, _, _, recovered⟩ := readGroups_emit file q caps
  obtain ⟨trace, offset, read, valid, fields, batches, eos, _, size⟩ := recovered.result
  refine ⟨file.readFile_complete, trace, offset, read, valid, fields, batches, ?_, by simpa using eos, size⟩
  have rows := congrArg (List.flatMap (fun b : Arrow.RecursiveSchema.Binary.Rows.Observation => b.rows)) batches
  simp only [List.flatMap, File.denote, batch, List.map_flatten, List.map_map, Function.comp_def] at rows ⊢
  exact rows

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Binary
