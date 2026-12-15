module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Binary

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.File

open Silmaril.Relational
open Ordered.V2Plain.Binary
open Ordered.V2Plain.Binary.Writer (Bounds)
open Arrow.RecursiveSchema.Binary.Stream (read TraceWire)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback)

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits) (q : Scan.Projection file.schema)
  {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

/-- The checked native writer emits the independently packed bytes.
Required presence follows from the source masks under either chunk codec. -/
theorem emit_ipc (caps : Bounds ipc q file.groups) :
    emit ipc (Ordered.V2Plain.Binary.schema q) (file.groups.map (batch q)) = .ok (Writer.wire q file.groups) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Binary.emit_ipc file q caps

/-- Open the original bytes and traverse all groups before projection.
The actual group results feed the checked native writer. The schema
equality transports the request without changing its ordinal sequence.
This composition does not invoke the physical tree converter. -/
theorem readGroups_emit (caps : Bounds ipc q file.groups) :
    let bytes := Writer.wire q file.groups
    ∃ (c : Ordered.Checked) (eq : file.schema = c.schema) (gs : List (Scan.Columns c.schema Value)),
      let request : Scan.Projection c.schema := eq ▸ q
      Ordered.openFile limits file.bytes = .ok c ∧
      (List.range c.snapshot.groupCount).mapM (Ordered.Codec.readGroup c limits) = .ok gs ∧
      gs = (eq ▸ file.groups) ∧
      emit ipc (Ordered.V2Plain.Binary.schema request) (gs.map (batch request)) = .ok bytes ∧
      Readback ipc (Ordered.V2Plain.Binary.schema q) (file.groups.map (batch q)) bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Binary.readGroups_emit file q caps

/-- The strict IPC trace preserves the ordered batches and, after
flattening, the projection of the actual ordered table. EOS exhausts the bytes. -/
theorem readFile_ipc (caps : Bounds ipc q file.groups) :
    let bytes := Writer.wire q file.groups
    Ordered.Codec.readFile limits file.bytes = .ok file.denote ∧
    ∃ trace offset, read ipc bytes = .ok trace ∧ TraceWire ipc bytes trace ∧
      trace.schema = Ordered.V2Plain.Binary.schema q ∧ trace.batches.map (·.observed) = file.groups.map (batch q) ∧
      trace.batches.flatMap (·.observed.rows) = file.denote.rows.map (row q) ∧
      trace.terminal = .eos file.groups.length offset ∧ offset + 8 = bytes.len :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Binary.readFile_ipc file q caps

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.File
