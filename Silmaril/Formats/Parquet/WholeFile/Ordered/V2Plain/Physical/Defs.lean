module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical

open RecursiveSchema

/-- A flat slot starts a row. Only a present optional slot has level one. -/
def definition {α : Type} (layout : FlatColumn.Layout) (slot : Option α) : Nat :=
  if slot.isSome then layout.levels.maxDefinition else 0

def atom {α β : Type} (layout : FlatColumn.Layout) (wrap : α → β) (slot : Option α) :
    ListPath.Rows.Atom β :=
  ⟨0, definition layout slot, slot.map wrap⟩

/-- Additional policy for the physical reader's V2 level and checksum checks. -/
structure PageBounds (caps : RecursiveSchema.Chunk.Limits) (f : Page.Frame) : Prop where
  crc : f.value.crc = none
  body : f.value.compressedSize ≤ caps.maxBodyBytes
  levels : FlatColumn.pageSlots f.value ≤ caps.levels.values
  definitions : ∀ i, f.value.kind = .dataV2 i → i.definitionBytes ≤ caps.levels.bytes

/-- Numeric checks on the original uncompressed chunk. The stored size is
derived from its addressed frame chain. -/
structure ChunkBounds (caps : Tree.Physical.Limits) (c : Footer.ColumnChunk)
    (span : Footer.Span) (frames : List Page.Frame) : Prop where
  sizes : c.metadata.totalUncompressedSize = c.metadata.totalCompressedSize
  bytes : span.stop - span.start ≤ caps.rows.chunk.maxChunkBytes
  slots : c.metadata.numValues.toNat ≤ caps.rows.chunk.maxSlots
  rows : c.metadata.numValues.toNat ≤ caps.rows.chunk.maxRows
  pages : ∀ f ∈ frames, PageBounds caps.rows.chunk.toLimits f

def kind : WholeFile.Kind → Tree.Physical.Kind
  | .int32 _ => .mixed (.signed .int32)
  | .byteArray _ => .byteArray

def payload : (k : WholeFile.Kind) → WholeFile.Value k → Tree.Physical.Rows.Payload
  | .int32 _, x => .mixed (.signed (.int32 x))
  | .byteArray _, x => .byteArray x

/-- Compatibility of the compiled primitive path with an ordered field. -/
structure Matches (leaf : Tree.LeafPlan Tree.Physical.Kind) (field : String × WholeFile.Kind) : Prop where
  path : leaf.path.site.location.path = [field.1]
  flat : leaf.path.ancestors = []
  physical : leaf.path.kind = kind field.2
  nullable : leaf.path.site.nullable = (field.2.layout == .optional)

/-- Sufficient limits for a group position. Framing is shared with the
independent witness. The BYTE_ARRAY suffix fits inside the page. -/
structure ColumnBounds (limits : Int32ByteArrayGroup.Limits) (caps : Tree.Physical.Limits)
    (snapshot : Snapshot.Checked) (g : Footer.RowGroup) (ordinal : Nat) : Prop where
  framing : limits.column.framing = caps.rows.chunk.framing
  values : limits.maxValueBytes ≤ caps.values.valueBytes
  suffix : limits.column.maxPageBytes ≤ caps.values.totalBytes
  chunk : ∀ c span frames, g.columns[ordinal]? = some c →
    Page.columnSpan snapshot.footer.start c.metadata = some span →
    Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames →
    8 ∉ c.metadata.encodings ∧ ChunkBounds caps c span frames

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical
