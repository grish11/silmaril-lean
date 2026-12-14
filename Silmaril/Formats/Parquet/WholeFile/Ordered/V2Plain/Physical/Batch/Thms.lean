module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Trace
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Schema
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Group
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Stream

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch

open Silmaril.Relational RecursiveSchema
open Tree.Physical.Rows.Events (Signature eraseBatch projectObservation readProjected)
open Tree.Physical.Rows.Events.ToIpc (ipcObservation convert)
open Arrow.RecursiveSchema.Stream.Events (declarations fieldName)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)

section Trace

open Tree.Physical.Rows (cells Payload)
open Tree.Rows.Projection (Traces traceFor)
open ListPath.Rows (Atom)

variable {widths : Array Nat} {depth : Nat} {ls : List (Repeated.Leaf Tree.Physical.Kind)}
  {after : Traces Payload}

/-- On flat unit-width leaves, the trace at an ordinal recovers exactly
the corresponding row cells. The outer option records presence of the column. -/
theorem trace_column {rows : List Tree.Physical.Rows.Row} {i : Nat} {atoms : List (Atom Payload)}
    (single : ∀ l ∈ ls, Tree.Occurrences.width widths (.leaf l) = 1)
    (trace : traceFor cells widths ls.length depth (ls.map .leaf) rows = some after)
    (index : i < ls.length) (atColumn : after[i]? = some atoms) :
    rows.map (·[i]?) = atoms.map (fun a => some (a.word.map Tree.Physical.Rows.Value.leaf)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.trace_column
    single trace index atColumn

end Trace

variable {s : Scan.Schema String WholeFile.Kind} {limits : Int32ByteArrayGroup.Limits}
  {sl : Snapshot.Limits} {snapshot : Snapshot.Checked} {compiled : Tree.Physical.Compiled sl snapshot}
  {caps : Tree.Physical.Limits} {group : Nat} {g : Footer.RowGroup} {cols : Scan.Columns s WholeFile.Value}

/-- Derive the physical leaf positions, paths, kind, nullability and unit
widths from the compiled flat fields, including the root ordinal offset. -/
theorem flat_layout (flat : compiled.schema.fields = fields s) :
    compiled.leaves.size = s.width ∧
      (∀ i : Fin s.width, ∀ l, compiled.leaves[i.val]? = some l → Physical.Matches l (s.kind i)) ∧
      ∀ l ∈ List.ofFn (primitive s),
        Tree.Occurrences.width (Tree.Physical.Rows.schemaWidths compiled) (.leaf l) = 1 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.flat_layout
    flat

/-- The original event declarations fix the complete unprojected signature. -/
theorem source_signature (flat : compiled.schema.fields = fields s)
    {source : Tree.Physical.Rows.Events.Signature}
    (original : declarations source = (Tree.Physical.Rows.Events.fields compiled).map (fun f => (fieldName f, f))) :
    source = signature s :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.source_signature
    flat original

/-- The writer sees the ordered names, types and nullability of the
independently selected fields. -/
theorem schema_eq (p : Scan.Projection (signature s)) :
    schemaOfFor p.schema = Binary.schema (request p) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.schema_eq
    p

/-- Whole writer input for a checked flat group. A footer ordinal may
occur any number of times in the request. All payloads come from the
independent group witness, with no text interpretation of bytes. -/
theorem projected_batch (result : Tree.Physical.Rows.Checked compiled caps group)
    (p : Scan.Projection (signature s)) (flat : compiled.schema.fields = fields s)
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, Physical.ColumnBounds limits caps snapshot g i.val) :
    ipcObservation (projectObservation p result.observation) = Binary.batch (request p) cols :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.projected_batch
    result p flat groupAt wire bounds

/-- Selecting no fields preserves the group count and one empty row per
original row, before writer admission. -/
theorem empty_projection (result : Tree.Physical.Rows.Checked compiled caps group)
    {source : Tree.Physical.Rows.Events.Signature} :
    ipcObservation (projectObservation (⟨0, Fin.elim0⟩ : Scan.Projection source) result.observation) =
      ⟨result.observation.rowCount, List.replicate result.observation.rowCount []⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.empty_projection
    result

variable {file : File limits} {opened : Tree.Physical.Source limits.snapshot file.bytes}
  {selection : (source : Signature) → Scan.Projection source}

/-- A recursive open parses the independent footer and retains its original group indices. -/
theorem snapshot_exact (opened : Tree.Physical.Source limits.snapshot file.bytes) :
    opened.snapshot.bytes = file.bytes ∧ opened.snapshot.footer = file.footer ∧
      opened.snapshot.groupCount = file.groups.length ∧
      ∀ n, opened.snapshot.groupAt n = file.metadata.rowGroups[n]? :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.snapshot_exact
    opened

/-- A recursive open and checked groups suffice for actual projected EOS.
The schema and one batch per original group agree with the independent
file. The strict and recursive snapshots need not be identical. -/
theorem writer_inputs
    (admitted : Tree.Physical.openFile limits.snapshot file.bytes = .ok opened)
    (flat : opened.schema.schema.fields = fields file.schema)
    (bounds : ∀ g ∈ file.metadata.rowGroups, ∀ i : Fin file.schema.width,
      Physical.ColumnBounds limits caps opened.snapshot g i.val)
    (checked : ∀ n < file.groups.length,
      ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema caps n = .ok result)
    (selection : (source : Signature) → Scan.Projection source) :
    let q := request (selection (signature file.schema))
    ∃ events, readProjected limits.snapshot caps file.bytes selection = .ok events ∧
      events.2.termination = .eos ∧ schemaOfFor events.1 = Binary.schema q ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) = file.groups.map (Binary.batch q) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.writer_inputs
    admitted flat bounds checked selection

/-- The actual converter has exactly the result of passing the independent
schema and batches to the native writer, including its possible refusal. -/
theorem convert_eq
    (admitted : Tree.Physical.openFile limits.snapshot file.bytes = .ok opened)
    (flat : opened.schema.schema.fields = fields file.schema)
    (bounds : ∀ g ∈ file.metadata.rowGroups, ∀ i : Fin file.schema.width,
      Physical.ColumnBounds limits caps opened.snapshot g i.val)
    (checked : ∀ n < file.groups.length,
      ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema caps n = .ok result)
    (selection : (source : Signature) → Scan.Projection source) (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    let q := request (selection (signature file.schema))
    convert limits.snapshot caps ipc file.bytes selection =
      (Arrow.RecursiveSchema.Binary.Stream.Writer.emit ipc (Binary.schema q) (file.groups.map (Binary.batch q))).mapError
        Tree.Physical.Rows.Events.ToIpc.Error.writer :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.convert_eq
    admitted flat bounds checked selection ipc

/-- On actual conversion success the native reader recovers the independent
batches and exact EOS. Group success follows from the converter here. -/
theorem convert_readback
    (admitted : Tree.Physical.openFile limits.snapshot file.bytes = .ok opened)
    (flat : opened.schema.schema.fields = fields file.schema)
    (bounds : ∀ g ∈ file.metadata.rowGroups, ∀ i : Fin file.schema.width,
      Physical.ColumnBounds limits caps opened.snapshot g i.val)
    {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {bytes : KBytes}
    (written : convert limits.snapshot caps ipc file.bytes selection = .ok bytes) :
    let q := request (selection (signature file.schema))
    Arrow.RecursiveSchema.Binary.Stream.Writer.Readback ipc (Binary.schema q) (file.groups.map (Binary.batch q)) bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.convert_readback
    admitted flat bounds written

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch
