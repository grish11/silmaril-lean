module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection.Thms
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Examples
import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.Thms
import all Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Examples
import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Writer.Thms
import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Thms
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Formats.Arrow.MixedFlat.Defs

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

open FlatProjection.Events.ToIpc

/-- Two optional fields in request order. Only the null positions distinguish
their slots. The GZIP leaf at ordinal 1 is not requested. -/
@[expose] def zyBatches : Arrow.MixedFlat.Timestamp.Stream :=
  ⟨[⟨"z", true, .int32⟩, ⟨"y", true, .int32⟩],
    [⟨2, [.int32 [none, some 5], .int32 [some 5, none]]⟩]⟩

open Arrow.MixedFlat.Timestamp.Writer
open Arrow.MetadataWriter.Wire (schemaBytes batchBytes)
open Arrow.StreamWriter (envelopeBytes eos)

/-- One bodyless schema frame in projection order. -/
@[expose] def zySchemaFrame : KBytes :=
  envelopeBytes 192 ++ schemaBytes [⟨"z", true, .int32⟩, ⟨"y", true, .int32⟩] 0

/-- Each node has two slots and one null. Descriptor lengths exclude padding. -/
@[expose] def zyRecordFrame : KBytes :=
  let record : Arrow.RecordBatch :=
    ⟨2, [⟨2, 1⟩, ⟨2, 1⟩], [⟨0, 1⟩, ⟨8, 8⟩, ⟨16, 1⟩, ⟨24, 8⟩]⟩
  let z := Arrow.Writer.ColumnValues.int32 [none, some 5]
  let y := Arrow.Writer.ColumnValues.int32 [some 5, none]
  let body := (Arrow.Writer.packBuffers 0 (z.emit ++ y.emit)).2
  envelopeBytes 200 ++ (batchBytes record 32 ++ body)

@[expose] def zyWire : KBytes := zySchemaFrame ++ (zyRecordFrame ++ eos)

/-- The schema metadata occupies 192 bytes, the record metadata 200.
The body has two bitmap/value pairs padded to eight-byte boundaries. -/
structure ZyOutputFits (output : Arrow.ObservationLimits) : Prop where
  metadata : 200 ≤ output.ipc.metadataBytes
  body : 32 ≤ output.ipc.bodyBytes
  fields : 2 ≤ output.ipc.fields
  rows : 2 ≤ output.ipc.rows
  batches : 1 ≤ output.ipc.batches
  totalRows : 2 ≤ output.totalRows
  totalCells : 4 ≤ output.totalCells

private theorem zyConvert (output : Arrow.ObservationLimits) :
    convert {} output source #[2, 0] = (emit output zyBatches).mapError .writer := by
  rw [convert_eos zyRead rfl]
  exact congrArg (fun s => (emit output s).mapError FlatProjection.Events.ToIpc.Error.writer)
    (observation_int32_batches zyProjection)

/-- The projection laws admit the schema, record layout, body and metadata.
Kernel reduction checks metadata and native stream readback at every sufficient budget. -/
theorem zyWriter {output : Arrow.ObservationLimits} (fits : ZyOutputFits output) :
    emit output zyBatches = .ok zyWire ∧
      Arrow.MixedFlat.Timestamp.readSchema output.ipc zyWire = .ok (zyBatches.fields, 200) := by
  have size : zyProjection.schemaSize = 192 := by decide +kernel
  have caps : zyProjection.PrefixFits output :=
    ⟨fits.fields, by rw [size]; decide, by rw [size]; exact le_trans (by decide) fits.metadata,
      fits.batches, fits.totalRows, fits.totalCells⟩
  have records (j : Fin zy.snapshot.metadata.rowGroups.length) : zyProjection.RecordFits j output := by
    have first : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst j
    exact ⟨fits.rows, by decide, fits.metadata, by decide, fits.body, by decide⟩
  have admitted := (serialize_int32_records_iff zyProjection caps records zyWire).mpr
  rw [show zyProjection.ipcStream = zyBatches from rfl] at admitted
  obtain ⟨⟨m, b, w, r, n⟩, t, c⟩ := output
  obtain ⟨hm, hb, hw, hr, hn, ht, hc⟩ := fits
  dsimp only at hm hb hw hr hn ht hc
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hw
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨remaining, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [emit, admitted]
  · -- At EOS the native reader can have zero or positive fuel left.
    constructor
    · cases remaining <;> rfl'
    · rfl'
  · refine ⟨fun j => ?_, by rfl'⟩
    have first : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst j
    rfl'

/-- The original file converts to these exact bytes. Native readback
recovers the projected fields and slots through the final IPC EOS. -/
theorem zyIpc_of_limits {output : Arrow.ObservationLimits} (fits : ZyOutputFits output) :
    convert {} output source #[2, 0] = .ok zyWire ∧
      Arrow.MixedFlat.Timestamp.read output zyWire = .ok zyBatches ∧
      Arrow.MixedFlat.Timestamp.BatchesWire output zyWire zyBatches.fields output.ipc.batches 0 200
        zyBatches.batches := by
  obtain ⟨written, schema⟩ := zyWriter fits
  have native := emit_readback written
  obtain ⟨start, read, batches⟩ := Arrow.MixedFlat.Timestamp.read_wire native
  have eq : start = 200 := congrArg Prod.snd (Except.ok.inj (read.symm.trans schema))
  exact ⟨by rw [zyConvert, written]; rfl, native, eq ▸ batches⟩

private theorem zyLimits_of_emit {output : Arrow.ObservationLimits} {bytes : KBytes}
    (written : emit output zyBatches = .ok bytes) : ZyOutputFits output := by
  obtain ⟨_, _, _, records, _⟩ := emit_wire written
  let batch := zyBatches.batches[0]'(by decide)
  have checked : checkRecord output zyBatches.fields batch = .ok () := by
    cases h : emitRecord output zyBatches.fields batch with
    | error cause =>
      rw [show zyBatches.batches.zipIdx = [(batch, 0)] from rfl] at records
      simp [h, Except.mapError, bind, Except.bind] at records
    | ok frame =>
      obtain ⟨_, admitted, _⟩ := emitRecord_wire h
      exact admitted
  have batches : 1 ≤ output.ipc.batches := by
    by_contra h
    have bad : zyBatches.batches.length > output.ipc.batches := Nat.lt_of_not_ge h
    simp [emit, serialize, bad, bind, Except.bind] at written
  simp [checkRecord, zyBatches, batch, bufferSizes, Arrow.Writer.ColumnValues.bufferSizes,
    Arrow.Writer.padding, Arrow.Body.checkBudget, bind, Except.bind, Except.mapError] at checked
  split_ifs at checked
  constructor <;> omega

/-- For this fixed projection the seven output limits are also necessary.
Whenever conversion succeeds it produces the same framed bytes. -/
theorem zyIpc_iff (output : Arrow.ObservationLimits) (bytes : KBytes) :
    convert {} output source #[2, 0] = .ok bytes ↔ ZyOutputFits output ∧ bytes = zyWire := by
  constructor
  · intro written
    rw [zyConvert] at written
    cases h : emit output zyBatches with
    | error cause => simp [h, Except.mapError] at written
    | ok actual =>
      have fits := zyLimits_of_emit h
      rw [(zyWriter fits).1] at written
      exact ⟨fits, (Except.ok.inj written).symm⟩
  · rintro ⟨fits, rfl⟩
    exact (zyIpc_of_limits fits).1

/-- The first and second validity bytes mark opposite slots in the
32-byte body. The final eight bytes are the modern EOS envelope. -/
theorem zyWire_layout :
    zyWire.wf = true ∧ zyWire.len = 448 ∧ zyWire.read 408 1 = 2 ∧ zyWire.read 424 1 = 1 ∧
      zyWire.read 440 8 = 0xffffffff := by decide +kernel

/-- The unchanged projection converts and reads back under default limits,
with rows (null, 5) then (5, null). -/
theorem zyIpc :
    ∃ wire, convert {} {} source #[2, 0] = .ok wire ∧
      Arrow.MixedFlat.Timestamp.read {} wire = .ok zyBatches := by
  obtain ⟨written, read, _⟩ := zyIpc_of_limits (output := {}) (by constructor <;> decide)
  exact ⟨zyWire, written, read⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples
