module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain

open Silmaril.Relational
open Int32ByteArrayGroup (Limits)

/-- The footer leaf at a table position, including the physical repetition. -/
def leaf (field : String × Kind) : Footer.SchemaElement :=
  ⟨some field.2.physical, none, some field.2.layout.repetition, field.1, none⟩

/-- The existing two independent page interpretations at codec 0.
The value cap applies only to present BYTE_ARRAY values. -/
def PageSlots (limits : Limits) (bytes : Bytes) (frame : Page.Frame) :
    (kind : Kind) → List (Option (Value kind)) → Prop
  | .int32 layout, slots => Int32ByteArrayGroup.V2Plain.FrameSlots layout 0 bytes frame slots ∧
      Int32ByteArrayGroup.V2Plain.PageFits limits.column frame.value
  | .byteArray layout, slots => Int32ByteArrayGroup.V2Plain.ByteArray.FrameSlots layout bytes frame slots ∧
      Int32ByteArrayGroup.V2Plain.PageFits limits.column frame.value ∧
      ∀ v ∈ slots.filterMap id, v.length ≤ limits.maxValueBytes

/-- Every position covers exactly one chunk. Name and physical type
agreement follow from the ordered footer invariants. -/
def Group (limits : Limits) (bytes : Bytes) (footerStart : Nat) (schema : Scan.Schema String Kind)
    (g : Footer.RowGroup) (cols : Scan.Columns schema Value) : Prop :=
  cols.rowCount = g.numRows.toNat ∧ ∀ i : Fin schema.width, ∃ c span frames pages,
    g.columns[i.val]? = some c ∧ c.metadata.numValues = g.numRows ∧ c.metadata.codec = 0 ∧
    Page.columnSpan footerStart c.metadata = some span ∧
    Page.HeaderWire.ChunkFrames limits.column.framing bytes span frames ∧
    List.Forall₂ (fun f xs => PageSlots limits bytes f (schema.kind i).2 xs) frames pages ∧
    cols.values i = pages.flatten

/-- A complete flat table with all groups and all leaves in footer order.
No successful snapshot, callback or column read is a premise. -/
structure File (limits : Limits) where
  bytes : Bytes
  footer : Footer.Span
  metadata : Footer.Metadata
  types : List String → Footer.FlatType
  framed : Footer.Framed limits.snapshot.footer.maxFooterBytes bytes footer
  wire : Footer.Wire.FlatMetadataWire types
    ⟨Footer.fileBytes bytes footer.start footer.stop, limits.snapshot.footer.compact, limits.snapshot.footer.varintMode⟩
    0 (Footer.footerLength bytes) metadata
  validated : Footer.FlatTypedValid types footer.start limits.snapshot.maxSchemaDepth metadata
  schema : Scan.Schema String Kind
  leaves : metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i))
  groups : List (Scan.Columns schema Value)
  ordered : List.Forall₂ (Group limits bytes footer.start schema) metadata.rowGroups groups

def File.denote {limits : Limits} (file : File limits) : Scan.Observation String Value :=
  ⟨file.schema, (file.groups.map AlignedColumns.toRows).flatten⟩

/-- Independent mixed tables at fixed snapshot and page-framing limits.
The other page and value caps may vary between derivations. -/
def valid (snapshot : Snapshot.Limits) (framing : Page.Limits) :
    FormatRelation (Scan.Observation String Value) :=
  fun bytes table => ∃ (limits : Limits) (file : File limits),
    limits.snapshot = snapshot ∧ limits.column.framing = framing ∧
    file.bytes = bytes ∧ file.denote = table

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
