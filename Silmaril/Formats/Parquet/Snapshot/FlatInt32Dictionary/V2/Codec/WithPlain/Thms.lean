module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Group
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.File

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain

open Silmaril.Relational
open DictionaryChunk.V2.Snappy.Scanner (Budget)

variable {l : Limits} {cap : Budget} {s : Bytes} {footerStart rows : Nat} {field : FlatScan.Field}
  {c : Footer.ColumnChunk} {m : Footer.ColumnMetadata} {chunk : Chunk}

/-- The witness binds the codec, both offsets, original frames and exact slot count. -/
theorem Chunk.Wire.frames (w : chunk.Wire l s footerStart field rows m) :
    m.codec = chunk.codec ∧ m.dictionaryPageOffset = chunk.dictionaryOffset ∧
    m.dataPageOffset = (chunk.dataStart : Int) ∧ Page.columnSpan footerStart m = some chunk.span ∧
    Page.readChunk (V2.Mixed.Layout.framing l m) s chunk.span = .ok chunk.frames ∧
    chunk.slots.length = rows :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.frames w

/-- Each bounded reader returns exactly the slots of its own chunk. -/
theorem readColumn_wire (i : Nat) (w : chunk.Wire l s footerStart field rows c.metadata)
    (budget : WithinBudget cap c.metadata) :
    ∃ v, readColumn l cap s footerStart rows i field c = .ok v ∧ v.cells.toList = chunk.slots :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.read i w budget

/-- Codec 1 without a dictionary selects exactly the bounded PLAIN scanner,
including its errors. The previous source refuses the very same column. -/
theorem snappy_plain (i : Nat) (snappy : c.metadata.codec = 1) (absent : c.metadata.dictionaryPageOffset = none) :
    readColumn l cap s footerStart rows i field c =
      (FlatScan.Snappy.V2.scanColumn l.plain.groups l.plain.pages cap.stored cap.expanded
        s footerStart field rows c).mapError (.plain i field.name) ∧
    V2.Codec.readColumn l cap s footerStart rows i field c = .error (.column i field.name (.column .missingDictionary)) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.plain i snappy absent

/-- Every other declaration keeps the previous result, including refusals. -/
theorem prior_column (i : Nat) (other : ¬ (c.metadata.codec = 1 ∧ c.metadata.dictionaryPageOffset = none)) :
    readColumn l cap s footerStart rows i field c = (V2.Codec.readColumn l cap s footerStart rows i field c).mapError .prior :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.prior i other

variable {fs : List FlatScan.Field} {g : Footer.RowGroup} {rs : Rows fs}

/-- Bind each physical leaf in order before assembling the group. -/
theorem decodeGroup_wire {sn : Snapshot.Checked} (index : Nat)
    (w : GroupWire l sn.bytes sn.footer.start fs g rs) (pos : 0 < fs.length)
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells)
    (caps : ∀ c ∈ g.columns, WithinBudget cap c.metadata) :
    rs.length = g.numRows.toNat ∧ decodeGroup l cap fs sn index g = .ok rs :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.group index w pos arity nonneg size budget caps

/-- Independent, bounded earlier columns suffice to propagate the first
column failure unchanged. There are no hypotheses on the remaining columns. -/
theorem decodeGroup_first_error {sn : Snapshot.Checked} (index : Nat)
    {before after : List ((FlatScan.Field × Footer.ColumnChunk) × Nat)}
    {field : FlatScan.Field} {c : Footer.ColumnChunk} {i : Nat} {e : Error}
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells)
    (split : (fs.zip g.columns).zipIdx = before ++ ((field, c), i) :: after)
    (earlier : ∀ x ∈ before, ∃ u : Chunk,
      u.Wire l sn.bytes sn.footer.start x.1.1 g.numRows.toNat x.1.2.metadata ∧ WithinBudget cap x.1.2.metadata)
    (failed : readColumn l cap sn.bytes sn.footer.start g.numRows.toNat i field c = .error e) :
    decodeGroup l cap fs sn index g = .error e :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.decodeGroup_first_error
    index arity nonneg size budget split earlier failed

/-- The first failed indexed read publishes no partial batch and retains
exactly the complete earlier groups. -/
theorem readAll_first_error {s : Bytes} {sn : Snapshot.Checked} {fs : List FlatScan.Field}
    {before after : List Nat} {i : Nat} {parts : List (Rows fs)} {e : Snapshot.Error Error}
    (opened : Snappy.openFile l s = .ok (sn, fs))
    (split : List.range sn.groupCount = before ++ i :: after)
    (earlier : before.mapM (sn.readGroup (decodeGroup l cap fs)) = .ok parts)
    (failed : sn.readGroup (decodeGroup l cap fs) i = .error e) :
    readAll l cap s = .ok ⟨ToIpc.schema fs, ⟨parts.map AlignedColumns.ofRows, .readError e⟩⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.first_error opened split earlier failed

variable (f : File l)

/-- The independent table has exactly the declared group and file counts. -/
theorem File.counts :
    f.parts.map List.length = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.parts.flatten.length : Int) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.counts f

/-- Opening and indexed reads preserve the exact descriptor and footer group order. -/
theorem File.readGroups (fits : f.Fits cap) :
    let decode := decodeGroup l cap f.fields
    ∃ sn, Snapshot.check (Failure := Snappy.Error) l.plain.snapshot f.bytes = .ok sn ∧
      sn.bytes = f.bytes ∧ sn.footer = f.footer ∧ sn.metadata = f.metadata ∧
      Snappy.openFile l f.bytes = .ok (sn, f.fields) ∧
      (List.range sn.groupCount).mapM (sn.readGroup decode) = .ok f.parts :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.source f fits

/-- One batch per footer group and the exact ordered table through EOS. -/
theorem File.readAll_eos (fits : f.Fits cap) :
    readAll l cap f.bytes =
      .ok ⟨ToIpc.schema f.fields, ⟨f.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l cap f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.events f fits

/-- Extra codec-0 declarations, group totals and half-open separation
characterize the stronger accounting of the original frames. -/
theorem File.layout_iff : f.LocalLayout ↔ f.LayoutRead :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.layout_iff f

/-- Existing three-branch file witnesses and limits suffice unchanged. -/
theorem readAll_prior_eos (previous : V2.Codec.File l) (fits : previous.Fits cap) :
    readAll l cap previous.bytes =
      .ok ⟨ToIpc.schema previous.fields, ⟨previous.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l cap previous.bytes).collect = .ok ⟨previous.denote, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.readAll_prior_eos previous fits

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
