module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Group
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.File

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy

open Silmaril.Relational
open DictionaryChunk.V2.Snappy.Scanner (Budget)
open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks)

variable {l : Limits} {cap : Budget} {s : Bytes} {start : Nat} {fs : List FlatScan.Field}
  {g : Footer.RowGroup} {rs : Rows fs}

/-- Each source ordinal reads exactly its column of the independent rows. -/
theorem GroupWire.scanColumn (w : GroupWire l s start fs g rs) (i : Fin fs.length) (c : Footer.ColumnChunk)
    (at_ : g.columns[i.val]? = some c)
    (stored : c.metadata.totalCompressedSize ≤ (cap.stored : Int))
    (expanded : c.metadata.totalUncompressedSize ≤ (cap.expanded : Int)) :
    DictionaryChunk.V2.Snappy.Scanner.scanColumn l.dictionary cap s start fs[i.val] g.numRows.toNat
      c.metadata = .ok (rs.map (· i)) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.column w i c at_ stored expanded

/-- All columns of a group are read in order with one dictionary per chunk. -/
theorem decodeGroup_wire {sn : Snapshot.Checked} (index : Nat)
    (w : GroupWire l sn.bytes sn.footer.start fs g rs) (pos : 0 < fs.length)
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells)
    (caps : ∀ c ∈ g.columns, c.metadata.totalCompressedSize ≤ (cap.stored : Int) ∧
      c.metadata.totalUncompressedSize ≤ (cap.expanded : Int)) :
    rs.length = g.numRows.toNat ∧ decodeGroup l cap fs sn index g = .ok rs :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.group index w pos arity nonneg size budget caps

variable (f : File l)

/-- The independent table has exactly the declared group and file counts. -/
theorem File.counts :
    f.parts.map List.length = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.parts.flatten.length : Int) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.counts f

/-- Original bytes, metadata, descriptor and every indexed group read. -/
theorem File.readGroups (fits : f.Fits cap) :
    let decode := decodeGroup l cap f.fields
    ∃ sn, Snapshot.check (Failure := Error) l.plain.snapshot f.bytes = .ok sn ∧
      sn.bytes = f.bytes ∧ sn.footer = f.footer ∧ sn.metadata = f.metadata ∧
      openFile l f.bytes = .ok (sn, f.fields) ∧
      (List.range sn.groupCount).mapM (sn.readGroup decode) = .ok f.parts :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.source f fits

/-- One batch per footer group and the exact ordered table through EOS. -/
theorem File.readAll_eos (fits : f.Fits cap) :
    readAll l cap f.bytes =
      .ok ⟨ToIpc.schema f.fields, ⟨f.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l cap f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.events f fits

/-- Required expanded and optional stored group totals and half-open
separation give exactly the stronger layout on the original frames.
These extra conditions are independent of source admission. -/
theorem File.layout_iff :
    ((∀ g ∈ f.metadata.rowGroups, GroupTotals g) ∧ DisjointChunks f.footer.start f.metadata.rowGroups) ↔
      f.LayoutRead :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.layout_iff f

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy
