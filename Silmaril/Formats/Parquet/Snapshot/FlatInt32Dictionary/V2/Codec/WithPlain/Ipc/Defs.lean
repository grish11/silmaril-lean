module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Source.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs

/-! Specialize the independent native V5 frame construction to INT32.
All output bounds depend only on field names, width and group sizes. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc

open Silmaril.Relational
open WholeFile.Ordered.V2Plain hiding File
open Arrow.RecursiveSchema.Batch.Writer (padded)

def layout : FlatPage.Layout → FlatColumn.Layout
  | .required => .required
  | .optional => .optional

def physical (fs : List FlatScan.Field) : Scan.Schema String WholeFile.Kind :=
  ⟨fs.length, fun i => (fs[i.val].name, .int32 (layout fs[i.val].layout))⟩

def identity (fs : List FlatScan.Field) := Scan.Projection.id (physical fs)

def columns (fs : List FlatScan.Field) (rs : Rows fs) : Scan.Columns (physical fs) WholeFile.Value :=
  AlignedColumns.ofRows rs

/-- Exact independent schema, one frame per group and the eight-byte EOS. -/
def wire (fs : List FlatScan.Field) (parts : List (Rows fs)) : KBytes :=
  Binary.Writer.wire (identity fs) (parts.map (columns fs))

def schemaMetadataBytes (fs : List FlatScan.Field) := Binary.Writer.schemaSize (identity fs)

/-- An INT32 column uses one field node and two buffer descriptors. -/
def recordMetadataBytes (width : Nat) := Arrow.MetadataWriter.Wire.batchSize width (width * 2)

/-- Padded validity bitmap and four bytes per slot, including null slots. -/
def bodyBytes (width rows : Nat) := width * (padded ((rows + 7) / 8) + padded (4 * rows))

def streamBytes (fs : List FlatScan.Field) (counts : List Nat) :=
  8 + schemaMetadataBytes fs + (counts.map fun n => 8 + recordMetadataBytes fs.length + bodyBytes fs.length n).sum + 8

/-- Sufficient numeric gates on the original descriptor and footer counts.
Record limits apply per group. No writer or reader result is supplied. -/
structure Bounds (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) (fs : List FlatScan.Field)
    (counts : List Nat) : Prop where
  batches : counts.length ≤ ipc.schema.ipc.batches
  fields : fs.length ≤ ipc.schema.ipc.fields
  depth : 0 < ipc.schema.depth
  schemaCap : schemaMetadataBytes fs ≤ ipc.schema.ipc.metadataBytes
  signedSchema : schemaMetadataBytes fs < 2^31
  records : ∀ n ∈ counts,
    n ≤ ipc.schema.ipc.rows ∧ n < 2^63 ∧ fs.length * n ≤ ipc.slots ∧
    recordMetadataBytes fs.length ≤ ipc.schema.ipc.metadataBytes ∧ recordMetadataBytes fs.length < 2^31 ∧
    bodyBytes fs.length n ≤ ipc.schema.ipc.bodyBytes ∧ bodyBytes fs.length n < 2^63

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
