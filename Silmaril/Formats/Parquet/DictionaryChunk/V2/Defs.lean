module

public import Silmaril.Formats.Parquet.DictionaryChunk.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs

/-! Independent bytes for one local, uncompressed INT32 dictionary chunk.
Every data page uses RLE_DICTIONARY. There is no PLAIN fallback in this relation. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2

/-- The level section and width-prefixed IDs occupy disjoint parts of the payload.
The dictionary itself is supplied once, for the entire chunk. -/
structure Block where
  frame : Page.Frame
  isCompressed : Bool
  definitions : Bytes
  width : UInt8
  runs : List UInt8
  indices : List Nat
  slots : List (Option Int32)

def Block.size (b : Block) : Nat :=
  b.definitions.length + (b.width :: b.runs).length

def Block.detail (b : Block) : Page.DataV2 :=
  ⟨b.slots.length, b.slots.countP Option.isNone, b.slots.length, 8, b.definitions.length, 0, b.isCompressed⟩

def Block.page (b : Block) (layout : FlatPage.Layout) : DataPage :=
  ⟨b.frame, ⟨⟨b.size, b.size⟩, ⟨0, if layout == .required then 0 else 1⟩, b.slots.length, 0, 8,
    .v2 b.detail.numNulls b.slots.length 0 b.definitions.length (some b.isCompressed)⟩⟩

/-- Hybrid consumes the whole suffix, with its usual final packed-group padding.
Only present slots correspond to lookups. No ID is allocated to a null. -/
structure Block.Wire (b : Block) (source : Bytes) (layout : FlatPage.Layout)
    (entries : Array Int32) : Prop where
  header : b.frame.value = ⟨b.size, b.size, none, .dataV2 b.detail⟩
  payload : (body source b.frame).toList = b.definitions.toList ++ b.width :: b.runs
  mask : FlatPage.MaskWire layout b.slots.length b.definitions (b.slots.map Option.isSome)
  width : b.width.toNat ≤ 32
  ids : Hybrid.Wire b.width.toNat (b.slots.filterMap id).length b.runs b.indices
  lookup : b.indices.map (fun i => entries[i]?) = (b.slots.filterMap id).map some

structure Block.Fits (b : Block) (limits : Limits) : Prop where
  size : b.size < 2 ^ 31
  stored : b.size ≤ limits.scalar.compressedBytes
  expanded : b.size ≤ limits.scalar.uncompressedBytes
  count : b.slots.length < Hybrid.runLimit
  slots : b.slots.length ≤ limits.scalar.levels.values
  levels : b.definitions.length ≤ limits.scalar.levels.bytes
  values : (b.slots.filterMap id).length ≤ limits.indices.values
  bytes : (b.width :: b.runs).length ≤ limits.indices.bytes

/-- Positions are absolute. The first data header follows the dictionary body.
No assumption about other columns or agreement of footer expanded totals is made. -/
structure ColumnWire (limits : Limits) (source : Bytes) (footerStart : Nat) (field : FlatScan.Field)
    (rows : Nat) (column : Footer.ColumnMetadata) (span : Footer.Span)
    (dictionary : Dictionary) (blocks : List Block) : Prop where
  path : column.pathInSchema = [field.name]
  physical : column.physicalType = .int32
  codec : column.codec = 0
  count : column.numValues = (rows : Int)
  noIndex : column.indexPageOffset = none
  start : 4 ≤ span.start
  stop : span.stop ≤ footerStart
  stored : column.totalCompressedSize = (span.stop : Int) - span.start
  leading : column.dictionaryPageOffset = some (span.start : Int)
  firstData : column.dataPageOffset = (dictionary.frame.payload.stop : Int)
  frames : Page.HeaderWire.DictionaryFrames limits.page source span dictionary.frame (blocks.map Block.frame)
  header : ∃ sorted, dictionary.frame.value =
    ⟨4 * dictionary.entries.size, 4 * dictionary.entries.size, none, .dictionary ⟨dictionary.entries.size, 0, sorted⟩⟩
  words : FlatColumn.Expanded.PlainInt32 (body source dictionary.frame).toList dictionary.entries.toList
  nonempty : blocks ≠ []
  data : ∀ b ∈ blocks, b.Wire source field.layout dictionary.entries
  total : (blocks.flatMap Block.slots).length = rows
  rowLimit : rows ≤ limits.maxRows
  entryLimit : dictionary.entries.size ≤ limits.maxEntries
  byteLimit : 4 * dictionary.entries.size ≤ limits.maxDictionaryBytes
  dataLimits : ∀ b ∈ blocks, b.Fits limits

end Silmaril.Formats.Parquet.DictionaryChunk.V2
