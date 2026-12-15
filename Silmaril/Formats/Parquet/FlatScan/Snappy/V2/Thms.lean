module

public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
import Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2.Read
import Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2.Checked

public section

namespace Silmaril.Formats.Parquet.FlatScan.Snappy.V2

open DictionaryChunk.V2.Snappy (Data)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted)

variable {l : FlatScan.Limits} {pages : ScalarPage.Limits} {s : Bytes} {footerStart rows : Nat} {field : FlatScan.Field}
  {span : Footer.Span} {bs : List Data} {m : Footer.ColumnMetadata} {c : Footer.ColumnChunk}
  {maxStored maxExpanded : Nat} {v : FlatScan.ColumnValues rows}

/-- The expanded value suffix contains exactly one four-byte word per present slot. -/
theorem PlainPage.expanded_length {b : Data} (w : PlainPage l pages s field.layout b) :
    b.expanded.length = 4 * (b.slots.filterMap id).length :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.length w

/-- The existing Snappy callback returns the independent ordered slots. -/
theorem decodePage_wire {b : Data} (w : PlainPage l pages s field.layout b) :
    FlatScan.Snappy.decodePage pages field b.frame.value (DictionaryChunk.body s b.frame) = .ok b.slots :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.page w

/-- The complete original frames start exactly at the declared first data offset. -/
theorem ColumnWire.framed (w : ColumnWire l pages s footerStart field rows m span bs) :
    Page.columnSpan footerStart m = some span ∧ Page.readChunk l.page s span = .ok (bs.map Data.frame) ∧
      (bs.map Data.frame).head?.map (fun f => (f.header.start : Int)) = some m.dataPageOffset :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.framed w

/-- Both sums count every header and raw level prefix once. The stored sum follows from framing. -/
theorem ColumnWire.sizes (w : ColumnWire l pages s footerStart field rows m span bs) :
    storedChunkBytes (bs.map Data.frame) = storedBytes bs ∧
      rawChunkBytes (bs.map Data.frame) = expandedBytes bs ∧ m.totalCompressedSize = (storedBytes bs : Int) :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.sizes w

/-- The additional declarations characterize used tags and exact original-frame totals. -/
theorem ColumnWire.declared_iff (w : ColumnWire l pages s footerStart field rows m span bs) :
    Declared m bs ↔ Accounted m (bs.map Data.frame) :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.declared_iff w

/-- The existing scanner succeeds without comparing the expanded chunk total. -/
theorem scanColumnSnappy_wire (w : ColumnWire l pages s footerStart field rows c.metadata span bs) :
    ∃ v, FlatScan.scanColumnSnappy l (FlatScan.Snappy.decodePage pages) s footerStart field rows c = .ok v ∧
      v.cells.toList = bs.flatMap Data.slots :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.bare w

/-- Success gives the same result as the existing scanner, with local format and budget checks. -/
theorem scanColumn_accounted (h : scanColumn l pages maxStored maxExpanded s footerStart field rows c = .ok v) :
    FlatScan.scanColumnSnappy l (FlatScan.Snappy.decodePage pages) s footerStart field rows c = .ok v ∧
    c.metadata.codec = 1 ∧ c.metadata.dictionaryPageOffset = none ∧ c.metadata.indexPageOffset = none ∧
    rows ≤ l.maxRows ∧ ∃ pos fs, Page.columnSpan footerStart c.metadata = some pos ∧
      4 ≤ pos.start ∧ pos.start < pos.stop ∧ pos.stop ≤ footerStart ∧ pos.stop ≤ s.length ∧
      Page.readChunk l.page s pos = .ok fs ∧
      fs.head?.map (fun f => (f.header.start : Int)) = some c.metadata.dataPageOffset ∧
      Accounted c.metadata fs ∧ storedChunkBytes fs ≤ maxStored ∧ rawChunkBytes fs ≤ maxExpanded :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.accounted h

/-- Independent bytes, declarations and both header-inclusive caps suffice. -/
theorem scanColumn_wire (w : ColumnWire l pages s footerStart field rows c.metadata span bs)
    (decl : Declared c.metadata bs) (stored : storedBytes bs ≤ maxStored) (expanded : expandedBytes bs ≤ maxExpanded) :
    ∃ v, scanColumn l pages maxStored maxExpanded s footerStart field rows c = .ok v ∧
      v.cells.toList = bs.flatMap Data.slots :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.complete w decl stored expanded

/-- On witnessed bytes the remaining checks are necessary as well as sufficient. -/
theorem scanColumn_ok_iff (w : ColumnWire l pages s footerStart field rows c.metadata span bs) :
    scanColumn l pages maxStored maxExpanded s footerStart field rows c = .ok v ↔
      Declared c.metadata bs ∧ storedBytes bs ≤ maxStored ∧ expandedBytes bs ≤ maxExpanded ∧
        v.cells.toList = bs.flatMap Data.slots :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.ok_iff w

end Silmaril.Formats.Parquet.FlatScan.Snappy.V2
