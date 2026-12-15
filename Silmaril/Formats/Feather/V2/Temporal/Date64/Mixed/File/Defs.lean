module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Footer.Defs

/-! Independent file index, visited block and ordered physical batches.
Payload witnesses do not require whole-day alignment or a successful read. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File

open Arrow

structure IndexAt (ipc : Limits) (input : KBytes) (ix : Index) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  footer : Metadata.Date64.Mixed.FooterAt ipc (input.slice span.start span.length) ix.schema ix.blocks
  schemaSize : Nat
  schemaPrefix : EnvelopeWire ipc input.toList 8 (.metadata schemaSize)
  message : Metadata.Date64.Mixed.SchemaMessage ipc (input.slice 16 schemaSize) ix.schema
  binding : List.Forall₂ Binding ix.schema.fields ix.fields
  fits : FileReader.BlocksFit span.start (16 + schemaSize) ix.blocks
  marker : EnvelopeWire ipc input.toList (span.start - 8) .eos

structure Batch where
  rows : Nat
  values : List Raw

/-- The schema bytes are shared with the index. No other block's
envelope, metadata, validity bitmap or words enter this witness. -/
structure BlockAt {ipc : Limits} {input : KBytes} {ix : Index} (w : IndexAt ipc input ix)
    (b : FileBlock) (x : Batch) where
  envelope : EnvelopeWire ipc input.toList b.offset (.metadata (b.metadataLength - 8))
  record : Mixed.RecordAt ipc (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
    (DateFile.bodySlice input b)
  rows : record.batch.rowCount = x.rows
  slots : record.values = x.values

def Records {ipc : Limits} {input : KBytes} {ix : Index} (w : IndexAt ipc input ix) (xs : List Batch) : Prop :=
  List.Forall₂ (fun b x => Nonempty (BlockAt w b x)) ix.blocks xs

def Budget (limits : ObservationLimits) (ix : Index) (rows : Nat) : Prop :=
  rows ≤ limits.totalRows ∧ ix.fields.length * rows ≤ limits.totalCells

def Observed (ix : Index) (x : Batch) (y : Mixed.Result) : Prop :=
  y.schema = ix.schema ∧ y.rowCount = x.rows ∧ List.Forall₂ Observes x.values y.columns

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File
