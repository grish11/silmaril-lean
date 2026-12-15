module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Defs

/-! Codec-0 flat INT32 chunks with a leading dictionary and per-page V2
RLE_DICTIONARY or PLAIN values. The original dictionary-only API is unchanged. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback

/-- The entire PLAIN suffix is a sequence of INT32 words. There is no ID
width byte or reference to the dictionary on this page. -/
structure PlainBlock where
  frame : Page.Frame
  isCompressed : Bool
  definitions : Bytes
  words : List UInt8
  slots : List (Option Int32)

def PlainBlock.size (b : PlainBlock) : Nat := b.definitions.length + b.words.length

def PlainBlock.detail (b : PlainBlock) : Page.DataV2 :=
  ⟨b.slots.length, b.slots.countP Option.isNone, b.slots.length, 0, b.definitions.length, 0, b.isCompressed⟩

def PlainBlock.page (b : PlainBlock) (layout : FlatPage.Layout) : DataPage :=
  ⟨b.frame, ⟨⟨b.size, b.size⟩, ⟨0, if layout == .required then 0 else 1⟩, b.slots.length, 0, 0,
    .v2 b.detail.numNulls b.slots.length 0 b.definitions.length (some b.isCompressed)⟩⟩

structure PlainBlock.Wire (b : PlainBlock) (source : Bytes) (layout : FlatPage.Layout) : Prop where
  header : b.frame.value = ⟨b.size, b.size, none, .dataV2 b.detail⟩
  payload : (body source b.frame).toList = b.definitions.toList ++ b.words
  mask : FlatPage.MaskWire layout b.slots.length b.definitions (b.slots.map Option.isSome)
  values : FlatColumn.Expanded.PlainInt32 b.words (b.slots.filterMap id)

structure PlainBlock.Fits (b : PlainBlock) (limits : Limits) : Prop where
  size : b.size < 2 ^ 31
  stored : b.size ≤ limits.scalar.compressedBytes
  expanded : b.size ≤ limits.scalar.uncompressedBytes
  count : b.slots.length < Hybrid.runLimit
  slots : b.slots.length ≤ limits.scalar.levels.values
  levels : b.definitions.length ≤ limits.scalar.levels.bytes

/-- The original page tag determines the interpretation of its value suffix. -/
inductive Data where
  | indexed (block : Block)
  | plain (block : PlainBlock)

def Data.frame : Data → Page.Frame
  | .indexed b => b.frame
  | .plain b => b.frame

def Data.slots : Data → List (Option Int32)
  | .indexed b => b.slots
  | .plain b => b.slots

def Data.page (layout : FlatPage.Layout) : Data → DataPage
  | .indexed b => b.page layout
  | .plain b => b.page layout

def Data.Wire (source : Bytes) (layout : FlatPage.Layout) (entries : Array Int32) : Data → Prop
  | .indexed b => b.Wire source layout entries
  | .plain b => b.Wire source layout

def Data.Fits (limits : Limits) : Data → Prop
  | .indexed b => b.Fits limits
  | .plain b => b.Fits limits

/-- One leading dictionary and the complete, nonempty chain of framed
data pages. Offsets and stored size refer to the original source bytes. -/
structure Leading (limits : Limits) (source : Bytes) (footerStart : Nat) (field : FlatScan.Field)
    (rows : Nat) (column : Footer.ColumnMetadata) (span : Footer.Span)
    (dictionary : Dictionary) (rest : List Page.Frame) : Prop where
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
  frames : Page.HeaderWire.DictionaryFrames limits.page source span dictionary.frame rest
  header : ∃ sorted, dictionary.frame.value =
    ⟨4 * dictionary.entries.size, 4 * dictionary.entries.size, none, .dictionary ⟨dictionary.entries.size, 0, sorted⟩⟩
  words : FlatColumn.Expanded.PlainInt32 (body source dictionary.frame).toList dictionary.entries.toList
  nonempty : rest ≠ []
  rowLimit : rows ≤ limits.maxRows
  entryLimit : dictionary.entries.size ≤ limits.maxEntries
  byteLimit : 4 * dictionary.entries.size ≤ limits.maxDictionaryBytes

/-- The same entries serve every indexed page. PLAIN pages neither use nor
replace them. No monotonicity of the page tags is assumed. -/
structure ColumnWire (limits : Limits) (source : Bytes) (footerStart : Nat) (field : FlatScan.Field)
    (rows : Nat) (column : Footer.ColumnMetadata) (span : Footer.Span)
    (dictionary : Dictionary) (blocks : List Data) : Prop where
  first : Leading limits source footerStart field rows column span dictionary (blocks.map Data.frame)
  data : ∀ b ∈ blocks, b.Wire source field.layout dictionary.entries
  total : (blocks.flatMap Data.slots).length = rows
  dataLimits : ∀ b ∈ blocks, b.Fits limits

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback
