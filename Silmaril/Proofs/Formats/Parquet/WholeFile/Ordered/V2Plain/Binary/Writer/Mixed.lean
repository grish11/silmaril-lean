module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Stream
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Examples
import all Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
open Arrow.RecursiveSchema.Binary.Stream (read)
open Arrow.RecursiveSchema.Binary.Stream.Writer (agrees)

private def ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
  { slots := 4
    schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 40 } } }

private def data := wire reversed mixed.groups

open Arrow.Writer (emitWords emitBitmap packBuffers)
open Arrow.RecursiveSchema.Writer.Wire (fieldPrefixWith)

private def buffers := [emitWords 1 [2], emitWords 4 [0, 0, 0], emitWords 1 [],
  emitWords 1 [1], emitWords 4 [5, 0]]

private theorem parts : (Binary.Writer.columns reversed Examples.columns).flatMap Column.pieces = buffers := by
  have b : emitBitmap [none, some ()] = emitWords 1 [2] := by
    change emitWords 1 (Arrow.Writer.bitmapWords [false, true]) = _
    rw [Arrow.Writer.bitmapWords.eq_1, Arrow.Writer.bitmapWords.eq_1]
    rfl
  have y : emitBitmap [some (), none] = emitWords 1 [1] := by
    change emitWords 1 (Arrow.Writer.bitmapWords [true, false]) = _
    rw [Arrow.Writer.bitmapWords.eq_1, Arrow.Writer.bitmapWords.eq_1]
    rfl
  have cols : Binary.Writer.columns reversed Examples.columns =
      [⟨("b", .byteArray .optional), [none, some Bytes.empty]⟩, ⟨("y", .int32 .optional), [some (5 : Int32), none]⟩] := rfl
  rw [cols]
  simp [WholeFile.Value, Column.pieces, Column.payloads, Column.bits, Column.windows,
    Arrow.RecursiveSchema.Batch.Writer.listOffsets]
  change [emitBitmap [none, some ()], emitWords 4 [0, 0, 0], emitWords 1 [],
    emitBitmap [some (), none], emitWords 4 [5, 0]] = _
  rw [b, y]
  rfl

private def schemaBytes := Arrow.MetadataWriter.Wire.messagePrefix 1 56 0 ++
  Arrow.MetadataWriter.Wire.schemaPayloadOf
    [fieldPrefixWith "b" true .binary [] ++ KBytes.empty, fieldPrefixWith "y" true (.wire .int32) [] ++ KBytes.empty]

private def batchRecord : Arrow.RecursiveSchema.Batch.Writer.Encoded :=
  let (descriptors, body) := packBuffers 0 buffers
  ⟨⟨2, [⟨2, 1⟩, ⟨2, 1⟩], descriptors⟩, body⟩

private def built := Arrow.RecursiveSchema.Stream.Writer.assemble
  (Arrow.StreamWriter.envelopeBytes 240 ++ schemaBytes)
  [Arrow.StreamWriter.envelopeBytes 216 ++ (Arrow.MetadataWriter.encode batchRecord.message ++ batchRecord.body)]

private theorem built_eq : data = built := by
  have head : header reversed = Arrow.StreamWriter.envelopeBytes 240 ++ schemaBytes := by
    unfold header Arrow.RecursiveSchema.Writer.Wire.metadataWith
    rw [show (Binary.schema reversed).fields = [.node "b" true .binary [], .node "y" true (.wire .int32) []] from rfl]
    simp [schemaBytes, Arrow.RecursiveSchema.Writer.Wire.fieldFragmentWith]
    rfl
  have r : record 2 (Binary.Writer.columns reversed Examples.columns) = batchRecord := by
    simp only [record, parts]
    rfl
  unfold data wire
  rw [head]
  change Arrow.RecursiveSchema.Stream.Writer.assemble _ [frame 2 (Binary.Writer.columns reversed Examples.columns)] = _
  simp only [frame, r]
  rfl

private theorem size : built.len = 520 := by decide +kernel

private theorem opened : Arrow.RecursiveSchema.readFrameFor Arrow.RecursiveSchema.Binary.Kind ipc.schema built =
    .ok (Binary.schema reversed, 248) := by rfl

private def first : Arrow.RecursiveSchema.Binary.Batch.Frame ipc (Binary.schema reversed) built 248 :=
  (Arrow.RecursiveSchema.Batch.readFrame ipc (Binary.schema reversed) built 248).toOption.get (by rfl)

private def observed : Arrow.RecursiveSchema.Binary.Batch.Observation :=
  ⟨2, [.node ⟨#[true, true], #[false, true]⟩ (.binary [none, some KBytes.empty]) [],
    .node ⟨#[true, true], #[true, false]⟩ (.standard (.int32 [5, 0])) []]⟩

private theorem physical : Arrow.RecursiveSchema.Binary.Batch.decode first = .ok observed := by rfl

private theorem project : Arrow.RecursiveSchema.Batch.Rows.projectWith Arrow.RecursiveSchema.Binary.Rows.index
    Arrow.RecursiveSchema.Binary.Rows.projector 1 observed = .ok (Binary.batch reversed Examples.columns) := by
  simp only [Arrow.RecursiveSchema.Batch.Rows.projectWith, observed, List.map_cons, List.map_nil,
    Arrow.RecursiveSchema.Batch.Rows.IndexedColumn.ofColumnWith]
  rfl

private theorem decoded : Arrow.RecursiveSchema.Binary.Stream.observer.decode first =
    .ok (Binary.batch reversed Examples.columns) := by
  unfold Arrow.RecursiveSchema.Binary.Stream.observer Arrow.RecursiveSchema.Binary.Rows.decode
  simp only [physical, Except.mapError, bind, Except.bind, show ipc.schema.depth = 1 from rfl, project]
  rfl

open Arrow.RecursiveSchema.Binary.Stream (observer)
open Arrow.RecursiveSchema.Stream (pollWith pollRecordWith readWith readTraceWith drainWith)

private def completed : Arrow.RecursiveSchema.Stream.Completed Arrow.RecursiveSchema.Binary.Rows.Observation :=
  ⟨0, 248, 216, 40, Binary.batch reversed Examples.columns⟩

private theorem poll (wf : built.wf = true) :
    pollWith observer ipc (Binary.schema reversed) built wf 0 248 (0 + 1) = .yield completed := by
  have env : Arrow.readEnvelope ipc.schema.ipc built 248 = .ok (.metadata 216) := rfl
  have record : Arrow.RecursiveSchema.Batch.readMetadataFrame ipc (Binary.schema reversed) built 248 216 wf env =
      .ok first := rfl
  change pollRecordWith observer ipc (Binary.schema reversed) built wf 0 248 216 env 1 = _
  simp only [pollRecordWith, record, decoded]
  rfl

private theorem native : read ipc built = .ok ⟨Binary.schema reversed, 248, [completed], .eos 1 512⟩ := by
  have stop (wf : built.wf = true) : pollWith observer ipc (Binary.schema reversed) built wf 1 512 0 =
      .stop (.eos 1 512) := rfl
  have start : readTraceWith observer ipc built =
      .ok ⟨Binary.schema reversed, 248, [completed], .eos 1 512⟩ := by
    unfold readTraceWith
    split
    · simp_all [opened]
    · rename_i schema offset success
      cases Except.ok.inj (opened.symm.trans success)
      simp only [show ipc.schema.ipc.batches = 1 from rfl, drainWith, Nat.zero_add, poll,
        show completed.next = 512 from rfl, stop]
      rfl
  unfold Arrow.RecursiveSchema.Binary.Stream.read readWith
  rw [start]
  rfl

private theorem bounds : Bounds ipc reversed mixed.groups := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g mem
  cases List.mem_singleton.mp mem
  constructor <;> decide +kernel

open RecursiveSchema.Tree.Physical.Rows.Events.ToIpc (convert)

public theorem mixed_ipc :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 4
        schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 40 } } }
    ∃ bytes, convert limits.snapshot physicalCaps output source (fun s => ⟨s.width, Fin.rev⟩) = .ok bytes ∧
      bytes.len = 520 ∧ Arrow.RecursiveSchema.Binary.Stream.Writer.Readback output
        ⟨[.node "b" true .binary [], .node "y" true (.wire .int32) []]⟩
        [⟨2, [[none, some (.int32 5)], [some (.binary []), none]]⟩] bytes := by
  have emitted : convert limits.snapshot physicalCaps ipc source (fun s => ⟨s.width, Fin.rev⟩) = .ok built := by
    have eq := convert_serialized mixed eligible (fun s => ⟨s.width, Fin.rev⟩) bounds
    change convert _ _ _ _ _ = match read ipc data with
      | .error cause => .error (.writer (.readback cause))
      | .ok trace =>
        if agrees 1 (Binary.schema reversed) [Binary.batch reversed Examples.columns] trace then .ok data
        else .error (.writer .readbackMismatch) at eq
    rw [built_eq, native] at eq
    exact eq
  exact ⟨built, emitted, size, Physical.Open.convert_readback eligible emitted⟩

public theorem mixed_body_refused :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 4
        schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 39 } } }
    convert limits.snapshot physicalCaps output
      source (fun s => ⟨s.width, Fin.rev⟩) = .error (.writer (.batch 0 (.ipc (.limit .bodyBytes)))) := by
  dsimp only
  rw [mixed_reordered_convert]
  rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
