module

public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Day.Defs
public import Silmaril.Formats.Arrow.DateFile.Defs

/-! Arrow 0.16.0 feather.cc writes Date32Array as INT32 with DateMetadata
and reconstructs date32(). IPC Schema.fbs DATE/DAY carries the same signed
days since 1970-01-01. This overlap is one nullable field, without dictionary
or compression. Only the shared positional Scan concatenates the records. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Date32

open Arrow V2.Temporal.Metadata

abbrev Days := List (Option Int32)

def field (name : String) : DateStream.Field := ⟨name, true, .day⟩

def civil (days : Days) : DateValues.Column := days.map (Option.map DateInterop.Date32.toCivil)

def column (name : String) (days : Days) : V1.Physical.PhysicalColumn :=
  ⟨name, .int32, .temporal .date (days.map (Option.map V1.Fixed.Scalar.int32))⟩

def scan (name : String) (batches : List Days) : Ordered.Observation :=
  Ordered.ofColumns batches.flatten.length [column name batches.flatten]
    (by simp only [Ordered.Aligned, List.mem_singleton, forall_eq, column, Ordered.payload]
        exact List.length_map ..)

def record (days : Days) (bitmap data : Buffer) : RecordBatch :=
  ⟨days.length, [⟨days.length, days.countP Option.isNone⟩], [bitmap, data]⟩

/-- The physical word is present even for a null. Null payload bits are unconstrained. -/
def Slot (bitmap data : KBytes) (i : Nat) (day : Option Int32) : Prop :=
  ∃ valid word, Body.validAt bitmap i = some valid ∧ data.readLE (4 * i) 4 = some word ∧
    day = if valid then some (Int32.ofNat word) else none

structure RecordAt (limits : Limits) (input : KBytes) (block : FileBlock) (days : Days) where
  bitmap : Buffer
  data : Buffer
  envelope : EnvelopeWire limits input.toList block.offset (.metadata (block.metadataLength - 8))
  metadata : BatchAt limits (DateFile.metadataSlice input block) (record days bitmap data) block.bodyLength
  bodyLimit : block.bodyLength ≤ limits.bodyBytes
  ordered : BuffersFit block.bodyLength 0 [bitmap, data]
  bits : bitmap.length = 0 ∨ days.length ≤ 8 * bitmap.length
  words : 4 * days.length ≤ data.length
  slots : List.Forall₂
    (Slot (Body.sliceBuffer (DateFile.bodySlice input block) bitmap)
      (Body.sliceBuffer (DateFile.bodySlice input block) data)) (List.range days.length) days

/-- Aggregate row and cell bounds are profile conditions. DateFile itself
is indexed and enforces IPC limits on the index and each requested record. -/
structure FileAt (limits : ObservationLimits) (input : KBytes) (name : String) (batches : List Days) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  blocks : List FileBlock
  footer : Day.FooterAt limits.ipc (input.slice span.start span.length) name blocks
  schemaSize : Nat
  schemaPrefix : EnvelopeWire limits.ipc input.toList 8 (.metadata schemaSize)
  schema : Day.SchemaMessage limits.ipc (input.slice 16 schemaSize) name
  fits : FileReader.BlocksFit span.start (16 + schemaSize) blocks
  eos : EnvelopeWire limits.ipc input.toList (span.start - 8) .eos
  records : List.Forall₂ (fun b xs => Nonempty (RecordAt limits.ipc input b xs)) blocks batches
  rowLimit : batches.flatten.length ≤ limits.totalRows
  cellLimit : batches.flatten.length ≤ limits.totalCells

/-- A conclusion about the existing indexed reader, separate from membership. -/
def Reads {limits : ObservationLimits} {input : KBytes} {name : String} {batches : List Days}
    (w : FileAt limits input name batches) : Prop :=
  ∃ idx, DateFile.readIndex limits.ipc input = .ok idx ∧
    idx.span = w.span ∧ idx.schemaSize = w.schemaSize ∧ idx.field = field name ∧ idx.blocks = w.blocks ∧
    idx.blocks.mapM (DateFile.readRecord limits.ipc input idx.field) = .ok (batches.map civil) ∧
    ∀ i, idx.readAt limits.ipc i = .ok ((batches.map civil)[i]?)

end Silmaril.Formats.Feather.Lattice.Lossless.Date32
