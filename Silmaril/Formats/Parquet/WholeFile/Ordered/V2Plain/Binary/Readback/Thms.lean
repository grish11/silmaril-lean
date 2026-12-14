module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Thms
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Frame
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Stream
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Checked

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback

open Silmaril.Relational
open Writer (columns frame header schemaSize wire RecordBounds Bounds)
open Arrow.StreamWriter (Window)
open Arrow.RecursiveSchema.Stream (Completed)
open Arrow.RecursiveSchema.Binary.Stream (read observer)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback emit_wire)
open RecursiveSchema.Tree.Physical.Rows.Events (Signature)
open RecursiveSchema.Tree.Physical.Rows.Events.ToIpc (convert)

variable {s : Scan.Schema String WholeFile.Kind} {groups : List (Scan.Columns s WholeFile.Value)}
  {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

/-- The native reader recovers each aligned group at its original ordinal
and stops at the final eight bytes. No source codec is involved. -/
theorem read_groups (q : Scan.Projection s) (slots : ∀ g ∈ groups, RequiredSlots q g)
    (caps : Bounds ipc q groups) :
    let bytes := wire q groups
    ∃ trace, read ipc bytes = .ok trace ∧ trace.schema = schema q ∧
      trace.schemaEnd = 8 + schemaSize q ∧ trace.batches.map Completed.observed = groups.map (batch q) ∧
      trace.terminal = .eos groups.length (bytes.len - 8) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.read_groups q slots caps

/-- Sufficient conditions for the checked writer, including its native
readback and comparison. Requiredness is checked only at requested positions. -/
theorem emit_groups (q : Scan.Projection s) (slots : ∀ g ∈ groups, RequiredSlots q g)
    (caps : Bounds ipc q groups) :
    emit ipc (schema q) (groups.map (batch q)) = .ok (wire q groups) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.emit_groups q slots caps

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits) (q : Scan.Projection file.schema)

/-- Read one independent group frame anywhere in a well-formed carrier.
The native observer recovers the complete ordered batch and the cursor
advances by exactly the frame extent, retaining alignment. -/
theorem read_record_at (g : Scan.Columns file.schema WholeFile.Value)
    (mem : g ∈ file.groups) (caps : RecordBounds ipc g.rowCount (columns q g))
    {input : KBytes} {start : Nat} (wf : input.wf = true) (aligned : start % 8 = 0)
    (atRecord : Window (frame g.rowCount (columns q g)) input start) :
    ∃ f, Arrow.RecursiveSchema.Batch.readFrame ipc (schema q) input start = .ok f ∧
      observer.decode f = .ok (batch q g) ∧
      f.next = start + (frame g.rowCount (columns q g)).len ∧ f.next % 8 = 0 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.read_record_at
    q g (requiredSlots file q g mem) caps wf aligned atRecord

/-- The native reader opens the exact named, positional V5 schema. -/
theorem open_file (caps : Bounds ipc q file.groups) :
    Arrow.RecursiveSchema.readFrameFor Arrow.RecursiveSchema.Binary.Kind ipc.schema (wire q file.groups) =
      .ok (schema q, 8 + schemaSize q) ∧ (header q).len = 8 + schemaSize q ∧ (header q).len % 8 = 0 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.open_groups q (requiredSlots file q) caps

/-- Strict EOS follows the last group, even at the batch limit. A
zero-width request retains each original group and its row count. -/
theorem read_file (caps : Bounds ipc q file.groups) :
    let bytes := wire q file.groups
    ∃ trace, read ipc bytes = .ok trace ∧ trace.schema = schema q ∧
      trace.schemaEnd = 8 + schemaSize q ∧ trace.batches.map Completed.observed = file.groups.map (batch q) ∧
      trace.terminal = .eos file.groups.length (bytes.len - 8) :=
  read_groups q (requiredSlots file q) caps

/-- The same bounds suffice for the checked writer's depth-limited
schema and cell comparison. Binary values require no UTF-8 condition. -/
theorem emit_file (caps : Bounds ipc q file.groups) :
    emit ipc (schema q) (file.groups.map (batch q)) = .ok (wire q file.groups) :=
  emit_groups q (requiredSlots file q) caps

/-- All physical leaves satisfy the flat codec-0 V2 PLAIN profile
before projection. The actual converter emits these independent bytes
and the native reader certifies their schema, ordered batches and EOS. -/
theorem convert_file {caps : RecursiveSchema.Tree.Physical.Limits}
    (eligible : Physical.Open.Eligible file caps)
    (selection : (source : Signature) → Scan.Projection source)
    (bounds : Bounds ipc (Physical.Batch.request (selection (Physical.Batch.signature file.schema))) file.groups) :
    let q := Physical.Batch.request (selection (Physical.Batch.signature file.schema))
    convert limits.snapshot caps ipc file.bytes selection = .ok (wire q file.groups) ∧
      Readback ipc (schema q) (file.groups.map (batch q)) (wire q file.groups) := by
  have emitted := emit_file file _ bounds
  refine ⟨?_, (emit_wire emitted).2⟩
  rw [Physical.Join.convert_eq eligible, emitted]; rfl

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback
