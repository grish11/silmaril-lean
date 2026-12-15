module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.File.Reader.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Defs
public import Silmaril.Formats.Arrow.DateFile.Defs

/-! Independent [IPC footer and block](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs)
witnesses for the mixed Decimal128 profile. The footer and embedded
schema can encode the same defaults differently. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed.File

open Arrow V1.FlatBuffers Temporal
open V1 (FBTable)

structure FooterAt (ipc : Limits) (s : KBytes) (ix : Index) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : Metadata.RootAt ipc s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : Mixed.SchemaAt ipc s payload ix.fields
  dictionaries : Metadata.EmptyVector s root 2 24
  vector : Metadata.VectorAt s root 3 24 8 first ix.blocks.length
  budget : ix.blocks.length ≤ ipc.batches
  entries : List.Forall₂ (fun i b => Metadata.BlockAt s (first + 24 * i) b)
    (List.range ix.blocks.length) ix.blocks

/-- Global framing and contiguous coverage, without any record parse. -/
structure Layout (ipc : Limits) (input : KBytes) (ix : Index) (embedded : List Mixed.Field) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  footer : FooterAt ipc (input.slice span.start span.length) ix
  schemaSize : Nat
  schemaPrefix : EnvelopeWire ipc input.toList 8 (.metadata schemaSize)
  message : Mixed.SchemaMessage ipc (input.slice 16 schemaSize) embedded
  fits : FileReader.BlocksFit span.start (16 + schemaSize) ix.blocks
  marker : EnvelopeWire ipc input.toList (span.start - 8) .eos

/-- Both byte tables describe the same ordered list. The companion
timestamp policy admits only an absent zone or UTC. -/
structure IndexAt (ipc : Limits) (input : KBytes) (ix : Index)
    extends Layout ipc input ix ix.fields where
  zones : ix.fields.all supportedZone = true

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

/-- Only checked mode imposes a mathematical precision bound. -/
def Batch.fits (mode : Mode) (x : Batch) : Prop :=
  match mode with
  | .physical => True
  | .checked => ∀ v ∈ x.values, Mixed.Fits v

def Observed (mode : Mode) (ix : Index) (x : Batch) (y : Mixed.Result) : Prop :=
  y.fields = ix.fields ∧ y.rowCount = x.rows ∧ List.Forall₂ Observes x.values y.columns ∧ x.fits mode

def Batch.valid (mode : Mode) (x : Batch) : Prop :=
  (∀ v ∈ x.values, Mixed.Valid v) ∧ x.fits mode

/-- The first decimal precision failure in the ordered raw columns. -/
def Batch.firstFailure (x : Batch) (j : Nat) : Prop :=
  ∃ before v after, x.values = before ++ v :: after ∧ before.length = j ∧
    (∀ u ∈ before, Mixed.Fits u) ∧ ¬ Mixed.Fits v

end Silmaril.Formats.Feather.V2.Decimal128.Mixed.File
