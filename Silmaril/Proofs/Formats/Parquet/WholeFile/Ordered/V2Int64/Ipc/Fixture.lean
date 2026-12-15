module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Schema
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Stream
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2Int64.Examples (limits schema batch)
open Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples (source original)
open Parquet.WholeFile.Ordered.V2Int64
open Arrow.RecursiveSchema
open Binary.Stream.Writer (serializeBatch emit)

private def ipc : Binary.Stream.Limits :=
  { slots := 6
    schema := { depth := 1, ipc := { fields := 1, rows := 6, batches := 1, bodyBytes := 56, metadataBytes := 152 } } }

private theorem bounds : Ipc.SchemaBounds ipc schema := by constructor <;> decide +kernel

private def record := serializeBatch ipc (Ipc.schema schema) (Ipc.batch batch)
private def part := record.toOption.get (by decide +kernel)
private def suffix := part ++ Arrow.StreamWriter.eos
private def wire := Ipc.header schema ++ suffix

private theorem valid : suffix.wf = true := by decide +kernel

/-- Expose the cached header length to the kernel without replacing either subtree. -/
private def front : KBytes :=
  .node 160 (Arrow.StreamWriter.envelopeBytes (Ipc.schemaSize schema))
    (Writer.Wire.metadataWith id (Ipc.schema schema))

private theorem exactFront : Ipc.header schema = front := by
  have size := (open_schema schema bounds suffix valid).2.1
  have n : 8 + Ipc.schemaSize schema = 160 := by decide +kernel
  rw [n] at size
  exact congrArg (fun k => KBytes.node k _ _) size

private theorem wf : (front ++ suffix).wf = true :=
  exactFront ▸ readFrameFor_source (open_schema schema bounds suffix valid).1

private def result := Stream.drainWith Binary.Stream.observer ipc (Ipc.schema schema) (front ++ suffix) wf 1 0 160 []
private def trace : Binary.Stream.Trace := ⟨Ipc.schema schema, 160, result.1, result.2⟩

open Batch.Rows (IndexedColumn)

/-- One equation of the recursive indexer suffices for the childless INT64 column. -/
private theorem unroll : IndexedColumn.ofColumnWith Binary.Rows.index =
    fun (.node presence payload children) =>
      .node presence (Binary.Rows.index payload) (children.map (IndexedColumn.ofColumnWith Binary.Rows.index)) :=
  by funext c; cases c; rw [IndexedColumn.ofColumnWith.eq_def]

private theorem checked :
    trace.terminal = .eos 1 376 ∧ Binary.Stream.Writer.agrees 1 (Ipc.schema schema) [Ipc.batch batch] trace = true := by
  unfold trace result Binary.Stream.observer Binary.Rows.decode Batch.Rows.projectWith
  rw [unroll]
  decide +kernel

private theorem framed : record = .ok part ∧ part.len = 216 := by
  have h : some part = record.toOption := Option.some_get _
  constructor
  · cases e : record <;> simp_all [Except.toOption]
  · decide +kernel

private theorem serialized :
    Binary.Stream.Writer.serialize ipc (Ipc.schema schema) [Ipc.batch batch] = .ok wire := by
  have h := serialize_after_schema bounds [batch] (by decide)
  have write : serializeBatch ipc (Ipc.schema schema) (Ipc.batch batch) = .ok part := framed.1
  simp only [List.map_cons, List.map_nil, Stream.Writer.writeRecordsWith, write, Except.map,
    Except.mapError] at h
  exact h

private theorem read : Binary.Stream.read ipc wire = .ok trace := by
  have opened := (open_schema schema bounds suffix valid).1
  rw [exactFront, show 8 + Ipc.schemaSize schema = 160 by decide +kernel] at opened
  have pull : Stream.readTraceWith Binary.Stream.observer ipc (front ++ suffix) = .ok trace := by
    unfold Stream.readTraceWith
    split
    · rename_i e bad
      rw [opened] at bad; contradiction
    · rename_i s offset success
      cases Except.ok.inj (opened.symm.trans success)
      rfl
  rw [wire, exactFront]
  simp only [Binary.Stream.read, Stream.readWith, pull, Except.mapError, bind, Except.bind, checked.1, pure, Except.pure]

private theorem emitted : emit ipc (Ipc.schema schema) [Ipc.batch batch] = .ok wire := by
  have same : Binary.Stream.Writer.agrees ipc.schema.depth (Ipc.schema schema) [Ipc.batch batch] trace = true :=
    checked.2
  simp only [emit, serialized, read, same, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem writer_file :
    let output : Binary.Stream.Limits :=
      { slots := 6
        schema := { depth := 1, ipc := { fields := 1, rows := 6, batches := 1, bodyBytes := 56, metadataBytes := 152 } } }
    ∃ bytes, Ipc.convert limits output schema source = .ok bytes ∧ bytes.len = 384 ∧
      Binary.Stream.Writer.Readback output (Ipc.schema schema) [Ipc.batch batch] bytes := by
  refine ⟨wire, ?_, ?_, (Binary.Stream.Writer.emit_wire emitted).2⟩
  · rw [Ipc.convert, original.2.2]
    exact congrArg (Except.mapError Ipc.Failure.writer) emitted
  · rw [wire, exactFront]
    change 160 + (part.len + 8) = 384
    rw [framed.2]

public theorem body_refused :
    let output : Binary.Stream.Limits :=
      { slots := 6
        schema := { depth := 1, ipc := { fields := 1, rows := 6, batches := 1, bodyBytes := 55, metadataBytes := 152 } } }
    Ipc.convert limits output schema source = .error (.writer (.batch 0 (.ipc (.limit .bodyBytes)))) := by
  intro output
  rw [Ipc.convert, original.2.2]
  rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc
