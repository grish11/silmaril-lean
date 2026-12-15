module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Defs
public import Silmaril.Formats.Parquet.PageBody.Defs

/-! Independent bytes of a local flat INT32 dictionary chunk with raw
Snappy compression. The codec-0 scanner does not admit this profile. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy

/-- Keep the original frame and both representations of its value suffix.
The definition bytes occur only in the raw prefix. -/
structure Data where
  frame : Page.Frame
  compressed : Bool
  tag : Int
  definitions : Bytes
  stored : List UInt8
  expanded : List UInt8
  slots : List (Option Int32)

def Data.sizes (b : Data) : ScalarPage.Sizes :=
  ⟨b.definitions.length + b.stored.length, b.definitions.length + b.expanded.length⟩

def Data.detail (b : Data) : Page.DataV2 :=
  ⟨b.slots.length, b.slots.countP Option.isNone, b.slots.length, b.tag, b.definitions.length, 0, b.compressed⟩

def Data.page (layout : FlatPage.Layout) (b : Data) : DataPage :=
  ⟨b.frame, ⟨b.sizes, ⟨0, if layout == .required then 0 else 1⟩, b.slots.length, 1, b.tag,
    .v2 b.detail.numNulls b.slots.length 0 b.definitions.length (some b.compressed)⟩⟩

/-- Nulls consume neither IDs nor words. Indexed values use the complete
width-prefixed hybrid suffix and in-range lookups in the leading dictionary. -/
structure Data.Wire (l : Limits) (s : Bytes) (layout : FlatPage.Layout) (entries : Array Int32) (b : Data) : Prop where
  header : b.frame.value = ⟨b.sizes.uncompressed, b.sizes.compressed, none, .dataV2 b.detail⟩
  payload : (body s b.frame).toList = b.definitions.toList ++ b.stored
  mask : FlatPage.MaskWire layout b.slots.length b.definitions (b.slots.map Option.isSome)
  suffix : PageBody.Expands (if b.compressed then .snappy else .uncompressed) b.stored b.expanded
  values : (b.tag = 0 ∧ FlatColumn.Expanded.PlainInt32 b.expanded (b.slots.filterMap id)) ∨
    (b.tag = 8 ∧ DictionaryIndex.ValuesWire l.indices entries (b.slots.filterMap id).length
      (.ofList b.expanded) (b.slots.filterMap id))
  storedWidth : b.sizes.compressed < 2 ^ 31
  expandedWidth : b.sizes.uncompressed < 2 ^ 31
  storedLimit : b.sizes.compressed ≤ l.scalar.compressedBytes
  expandedLimit : b.sizes.uncompressed ≤ l.scalar.uncompressedBytes
  count : b.slots.length < Hybrid.runLimit
  slots : b.slots.length ≤ l.scalar.levels.values
  levels : b.definitions.length ≤ l.scalar.levels.bytes

/-- Unlike V2 data, the *whole* leading body is a raw Snappy block. -/
structure Entries (l : Limits) (s : Bytes) (d : Dictionary) : Prop where
  header : ∃ sorted, d.frame.value.kind = .dictionary ⟨d.entries.size, 0, sorted⟩
  crc : d.frame.value.crc = none
  words : ∃ raw, Compression.Snappy.Wire.Decodes (body s d.frame).toList raw ∧
    FlatColumn.Expanded.PlainInt32 raw d.entries.toList
  size : d.frame.value.uncompressedSize = 4 * d.entries.size
  count : d.entries.size ≤ l.maxEntries
  stored : d.frame.value.compressedSize ≤ min l.maxDictionaryBytes l.scalar.compressedBytes
  expanded : d.frame.value.uncompressedSize ≤ min l.maxDictionaryBytes l.scalar.uncompressedBytes

/-- Source order and dictionary lifetime are fixed by the original frame
chain. There is no monotonicity assumption on the data-page tags. -/
structure ColumnWire (l : Limits) (s : Bytes) (footerStart : Nat) (field : FlatScan.Field)
    (rows : Nat) (m : Footer.ColumnMetadata) (span : Footer.Span) (d : Dictionary) (bs : List Data) : Prop where
  path : m.pathInSchema = [field.name]
  physical : m.physicalType = .int32
  codec : m.codec = 1
  count : m.numValues = (rows : Int)
  noIndex : m.indexPageOffset = none
  start : 4 ≤ span.start
  stop : span.stop ≤ footerStart
  stored : m.totalCompressedSize = (span.stop : Int) - span.start
  leading : m.dictionaryPageOffset = some (span.start : Int)
  firstData : m.dataPageOffset = (d.frame.payload.stop : Int)
  frames : Page.HeaderWire.DictionaryFrames l.page s span d.frame (bs.map Data.frame)
  entries : Entries l s d
  nonempty : bs ≠ []
  data : ∀ b ∈ bs, b.Wire l s field.layout d.entries
  total : (bs.flatMap Data.slots).length = rows
  rowLimit : rows ≤ l.maxRows

/-- Each size counts headers and raw levels once. Only the dictionary
and value suffixes can contribute different stored and expanded sizes. -/
def storedBytes (s : Bytes) (d : Dictionary) (bs : List Data) : Nat :=
  d.frame.header.stop - d.frame.header.start + (body s d.frame).length +
    (bs.map fun b => b.frame.header.stop - b.frame.header.start + b.sizes.compressed).sum

def expandedBytes (d : Dictionary) (bs : List Data) : Nat :=
  d.frame.header.stop - d.frame.header.start + 4 * d.entries.size +
    (bs.map fun b => b.frame.header.stop - b.frame.header.start + b.sizes.uncompressed).sum

/-- Additional footer checks. The physical wire already fixes the stored
total. Coverage imposes inclusion of used tags, without list minimality. -/
def Declared (m : Footer.ColumnMetadata) (d : Dictionary) (bs : List Data) : Prop :=
  0 ∈ m.encodings ∧ (∀ b ∈ bs, b.tag ∈ m.encodings ∧ (0 < b.definitions.length → 3 ∈ m.encodings)) ∧
    m.totalUncompressedSize = (expandedBytes d bs : Int)

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy
