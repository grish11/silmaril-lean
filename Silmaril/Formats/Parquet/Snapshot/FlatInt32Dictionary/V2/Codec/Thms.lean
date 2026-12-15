module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Group
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.File

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec

open Silmaril.Relational
open DictionaryChunk.V2.Snappy.Scanner (Budget)

variable {l : Limits} {cap : Budget} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {c : Footer.ColumnChunk} {m : Footer.ColumnMetadata} {chunk : Chunk}

/-- The witness binds the codec, both offsets, original frames and exact slot count. -/
theorem Chunk.Wire.frames (w : chunk.Wire l s start field rows m) :
    m.codec = chunk.codec ∧ m.dictionaryPageOffset = chunk.dictionaryOffset ∧
    m.dataPageOffset = (chunk.dataStart : Int) ∧ Page.columnSpan start m = some chunk.span ∧
    Page.readChunk (V2.Mixed.Layout.framing l m) s chunk.span = .ok chunk.frames ∧
    chunk.slots.length = rows :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.frames w

/-- Each bounded reader returns exactly the slots of its own chunk. -/
theorem readColumn_wire (i : Nat) (w : chunk.Wire l s start field rows c.metadata)
    (budget : WithinBudget cap c.metadata) :
    ∃ v, readColumn l cap s start rows i field c = .ok v ∧ v.cells.toList = chunk.slots :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.read i w budget

/-- Other codecs fail at the original ordinal without consulting a page. -/
theorem unsupported_codec (i : Nat) (h0 : c.metadata.codec ≠ 0) (h1 : c.metadata.codec ≠ 1) :
    readColumn l cap s start rows i field c = .error (.source (.column i field.name (.codec c.metadata.codec))) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.unsupported i h0 h1

/-- The Snappy branch requires a dictionary even if all data pages are PLAIN. -/
theorem snappy_without_dictionary (i : Nat) (snappy : c.metadata.codec = 1)
    (absent : c.metadata.dictionaryPageOffset = none) :
    readColumn l cap s start rows i field c = .error (.column i field.name (.column .missingDictionary)) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.missing i snappy absent

variable {fs : List FlatScan.Field} {g : Footer.RowGroup} {rs : Rows fs}

/-- Bind each physical leaf in order before assembling the group. -/
theorem decodeGroup_wire {sn : Snapshot.Checked} (index : Nat)
    (w : GroupWire l sn.bytes sn.footer.start fs g rs) (pos : 0 < fs.length)
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells)
    (caps : ∀ c ∈ g.columns, WithinBudget cap c.metadata) :
    rs.length = g.numRows.toNat ∧ decodeGroup l cap fs sn index g = .ok rs :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.group index w pos arity nonneg size budget caps

/-- The first failed indexed read publishes no partial batch and retains
exactly the complete earlier groups. -/
theorem readAll_first_error {s : Bytes} {sn : Snapshot.Checked} {fs : List FlatScan.Field}
    {before after : List Nat} {i : Nat} {parts : List (Rows fs)} {e : Snapshot.Error Snappy.Error}
    (opened : Snappy.openFile l s = .ok (sn, fs))
    (split : List.range sn.groupCount = before ++ i :: after)
    (earlier : before.mapM (sn.readGroup (decodeGroup l cap fs)) = .ok parts)
    (failed : sn.readGroup (decodeGroup l cap fs) i = .error e) :
    readAll l cap s = .ok ⟨ToIpc.schema fs, ⟨parts.map AlignedColumns.ofRows, .readError e⟩⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.first_error opened split earlier failed

variable (f : File l)

/-- The independent table has exactly the declared group and file counts. -/
theorem File.counts :
    f.parts.map List.length = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.parts.flatten.length : Int) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.counts f

/-- Opening and indexed reads preserve the exact descriptor and footer group order. -/
theorem File.readGroups (fits : f.Fits cap) :
    let decode := decodeGroup l cap f.fields
    ∃ sn, Snapshot.check (Failure := Snappy.Error) l.plain.snapshot f.bytes = .ok sn ∧
      sn.bytes = f.bytes ∧ sn.footer = f.footer ∧ sn.metadata = f.metadata ∧
      Snappy.openFile l f.bytes = .ok (sn, f.fields) ∧
      (List.range sn.groupCount).mapM (sn.readGroup decode) = .ok f.parts :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.source f fits

/-- One batch per footer group and the exact ordered table through EOS. -/
theorem File.readAll_eos (fits : f.Fits cap) :
    readAll l cap f.bytes =
      .ok ⟨ToIpc.schema f.fields, ⟨f.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l cap f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.events f fits

/-- Extra codec-0 declarations, group totals and half-open separation
characterize the stronger accounting of the original frames. -/
theorem File.layout_iff : f.LocalLayout ↔ f.LayoutRead :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.layout_iff f

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec
