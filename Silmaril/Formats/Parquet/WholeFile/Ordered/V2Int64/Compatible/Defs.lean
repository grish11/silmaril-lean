module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Defs
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms

/-! Opt-in file evidence for the same flat INT64 pages and observations.
Only the independent schema root spelling can differ. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible

open Silmaril.Relational
open Codec.V2Plain.Layout (FrameTotals Separate)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted)

structure File (l : Limits) where
  bytes : Bytes
  footer : Footer.Span
  metadata : Footer.Metadata
  framed : Footer.Framed l.snapshot.footer.maxFooterBytes bytes footer
  wire : Footer.Wire.Compatible.MetadataWire (fun _ => .int64)
    ⟨Footer.fileBytes bytes footer.start footer.stop, l.snapshot.footer.compact, l.snapshot.footer.varintMode⟩
    0 (Footer.footerLength bytes) metadata
  valid : Footer.FlatTypedValid (fun _ => .int64) footer.start l.snapshot.maxSchemaDepth metadata
  schema : Schema
  leaves : metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i))
  groups : List (Scan.Columns schema Cell)
  ordered : List.Forall₂ (GroupWire l bytes schema) metadata.rowGroups groups

def File.denote {l : Limits} (f : File l) : Scan.Observation String Cell :=
  ⟨f.schema, (f.groups.map AlignedColumns.toRows).flatten⟩

/-- Account for complete original frames, in group and leaf order. Separation
is an extra local-file restriction on distinct chunks, including their headers. -/
def File.LocalLayout {l : Limits} (file : File l) : Prop :=
  ∃ ps : List (List Codec.V2Plain.Layout.Chunk),
    List.Forall₂ (fun g xs => FrameTotals g xs ∧ List.Forall₂ (fun c p =>
      Layout.Original l file.bytes file.footer.start c p ∧ Accounted c.metadata p.frames) g.columns xs)
      file.metadata.rowGroups ps ∧
    ps.flatten.Pairwise (fun a b => Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

/-- Keep the original bytes, footer, declarations, schema and ordered batches. -/
def ofStrict {l : Limits} (f : V2Int64.File l) : File l :=
  ⟨f.bytes, f.footer, f.metadata, f.framed, by exact Footer.Wire.Compatible.ofStrict f.wire, f.valid,
    f.schema, f.leaves, f.groups, f.ordered⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible
