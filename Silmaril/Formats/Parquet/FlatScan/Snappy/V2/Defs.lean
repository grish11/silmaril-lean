module

public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Checked.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Defs

/-! Independent physical INT32 bytes for a dictionary-free Snappy chunk. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatScan.Snappy.V2

open DictionaryChunk.V2.Snappy (Data)

/-- Reuse the raw definition mask and flag-selected value suffix.
Tag 0 excludes IDs. Only the scalar limits are used by this branch. -/
structure PlainPage (l : Limits) (pages : ScalarPage.Limits) (s : Bytes) (layout : FlatPage.Layout)
    (b : Data) : Prop where
  plain : b.tag = 0
  wire : b.Wire { scalar := pages } s layout #[]
  stored : b.sizes.compressed ≤ l.maxPageBytes
  expanded : b.sizes.uncompressed ≤ l.maxPageBytes

/-- The existing flat scanner permits only PLAIN and RLE declarations
and requires PLAIN for nonzero row counts. The positive span starts
at the first data header, with neither dictionary nor index offset. -/
structure ColumnWire (l : Limits) (pages : ScalarPage.Limits) (s : Bytes) (footerStart : Nat)
    (field : Field) (rows : Nat) (m : Footer.ColumnMetadata) (span : Footer.Span)
    (bs : List Data) : Prop where
  path : m.pathInSchema = [field.name]
  physical : m.physicalType = .int32
  codec : m.codec = 1
  count : m.numValues = (rows : Int)
  noDictionary : m.dictionaryPageOffset = none
  noIndex : m.indexPageOffset = none
  start : 4 ≤ span.start
  positive : span.start < span.stop
  stop : span.stop ≤ footerStart
  stored : m.totalCompressedSize = (span.stop : Int) - span.start
  firstData : m.dataPageOffset = (span.start : Int)
  allowed : ∀ code ∈ m.encodings, code = 0 ∨ code = 3
  plain : rows ≠ 0 → 0 ∈ m.encodings
  frames : Page.HeaderWire.ChunkFrames l.page s span (bs.map Data.frame)
  data : ∀ b ∈ bs, PlainPage l pages s field.layout b
  total : (bs.flatMap Data.slots).length = rows
  rowLimit : rows ≤ l.maxRows

def storedBytes (bs : List Data) : Nat :=
  (bs.map fun b => b.frame.header.stop - b.frame.header.start + b.sizes.compressed).sum

def expandedBytes (bs : List Data) : Nat :=
  (bs.map fun b => b.frame.header.stop - b.frame.header.start + b.sizes.uncompressed).sum

/-- Every frame uses PLAIN, even with no present values. A nonempty
raw definition section uses RLE. The expanded total includes headers. -/
def Declared (m : Footer.ColumnMetadata) (bs : List Data) : Prop :=
  0 ∈ m.encodings ∧ (∀ b ∈ bs, 0 < b.definitions.length → 3 ∈ m.encodings) ∧
    m.totalUncompressedSize = (expandedBytes bs : Int)

end Silmaril.Formats.Parquet.FlatScan.Snappy.V2
