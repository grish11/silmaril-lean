module

public import Silmaril.Formats.Feather.V2.Decimal128.File.Reader.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.Defs
public import Silmaril.Formats.Arrow.DateFile.Defs

/-! Independent [IPC footer and block](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs)
witnesses for the single-field Decimal128 profile. The footer and embedded
schema can encode the same defaults differently. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Decimal128.File

open Arrow V1.FlatBuffers Temporal
open V1 (FBTable)

structure FooterAt (ipc : Limits) (s : KBytes) (ix : Index) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : Metadata.RootAt ipc s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : Decimal128.SchemaAt ipc s payload ix.field
  dictionaries : Metadata.EmptyVector s root 2 24
  vector : Metadata.VectorAt s root 3 24 8 first ix.blocks.length
  budget : ix.blocks.length ≤ ipc.batches
  entries : List.Forall₂ (fun i b => Metadata.BlockAt s (first + 24 * i) b)
    (List.range ix.blocks.length) ix.blocks

/-- Global framing and contiguous coverage, without any record parse. -/
structure Layout (ipc : Limits) (input : KBytes) (ix : Index) (embedded : Decimal128.Field) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  footer : FooterAt ipc (input.slice span.start span.length) ix
  schemaSize : Nat
  schemaPrefix : EnvelopeWire ipc input.toList 8 (.metadata schemaSize)
  message : Decimal128.SchemaMessage ipc (input.slice 16 schemaSize) embedded
  fits : FileReader.BlocksFit span.start (16 + schemaSize) ix.blocks
  marker : EnvelopeWire ipc input.toList (span.start - 8) .eos

/-- Both original schemas independently bind to the same nullable Decimal128 field. -/
abbrev IndexAt (ipc : Limits) (input : KBytes) (ix : Index) := Layout ipc input ix ix.field

/-- Physical payload only. An oversized decimal coefficient, even at a
present slot, can have a well-formed signed 16-byte encoding. -/
def BlockAt (ipc : Limits) (input : KBytes) (b : FileBlock) (xs : Coefficients) : Prop :=
  EnvelopeWire ipc input.toList b.offset (.metadata (b.metadataLength - 8)) ∧
    Nonempty (RecordAt ipc (DateFile.metadataSlice input b) (DateFile.bodySlice input b) xs)

/-- Logical validity is independent of the index, payload layout and budgets. -/
def Mode.Accepts (mode : Mode) (f : Decimal128.Field) (xs : Coefficients) : Prop :=
  match mode with
  | .physical => True
  | .checked => FitsPrecision f.params xs

def Records (ipc : Limits) (input : KBytes) (ix : Index) (bs : List Coefficients) : Prop :=
  List.Forall₂ (BlockAt ipc input) ix.blocks bs

def total (bs : List Coefficients) : Nat := (bs.map List.length).sum

def Budget (limits : ObservationLimits) (rows : Nat) : Prop :=
  rows ≤ limits.totalRows ∧ rows ≤ limits.totalCells

end Silmaril.Formats.Feather.V2.Decimal128.File
