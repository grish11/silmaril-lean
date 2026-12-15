module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Group
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.File
import Silmaril.Formats.Arrow.Events.Thms

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed

open Silmaril.Relational
open DictionaryChunk.V2.Fallback (PlainBlock)

section Column

variable {l : FlatInt32.Limits} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {span : Footer.Span} {bs : List PlainBlock} {c : Footer.ColumnChunk}
  {limits : Limits} {m : Footer.ColumnMetadata} {chunk : Chunk}

/-- The dictionary-free scanner consumes all PLAIN pages in wire order. -/
theorem scanPlain_wire (w : PlainWire l s start field rows c.metadata span bs) :
    ∃ v, FlatScan.scanColumn l.groups (FlatScan.decodeInt32Page l.pages) s start field rows c = .ok v ∧
      v.cells.toList = bs.flatMap PlainBlock.slots :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.scanPlain w

/-- The offset, span, framing limits and ordered pages belong to one branch. -/
theorem Chunk.Wire.frames (w : chunk.Wire limits s start field rows m) :
    m.dictionaryPageOffset = chunk.dictionaryOffset ∧ m.dataPageOffset = (chunk.dataStart : Int) ∧
    Page.columnSpan start m = some chunk.span ∧
    Page.readChunk (chunk.framing limits) s chunk.span = .ok chunk.frames ∧ chunk.slots.length = rows :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.frames w

/-- Opt-in dispatch recovers the independent slots, including every null. -/
theorem readColumn_wire (w : chunk.Wire limits s start field rows c.metadata) :
    ∃ v, Internal.readColumn limits s start field rows c = .ok v ∧ v.cells.toList = chunk.slots :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.readColumn w

/-- An in-bounds but spurious dictionary offset selects the dictionary scanner.
Its error is returned even though the original PLAIN column reads successfully. -/
theorem spurious_dictionary (w : PlainWire limits.plain s start field rows c.metadata span bs)
    (budget : limits.dictionary.page = limits.plain.groups.page) (cap : rows ≤ limits.dictionary.maxRows) :
    let bad := { c with metadata := { c.metadata with dictionaryPageOffset := some c.metadata.dataPageOffset } }
    Internal.readColumn limits s start field rows bad = .error (.dictionary .dictionaryOffset) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.spurious_dictionary w budget cap

/-- A single metadata record cannot witness both modes. -/
theorem disjoint (p : PlainWire limits.plain s start field rows m span bs)
    {pos : Footer.Span} {d : DictionaryChunk.Dictionary} {ds : List DictionaryChunk.V2.Fallback.Data} :
    ¬ DictionaryChunk.V2.Fallback.ColumnWire limits.dictionary s start field rows m pos d ds := by
  intro w
  cases p.noDictionary.symm.trans w.first.leading

end Column

variable {l : Limits} {s : Bytes} {start : Nat} {fs : List FlatScan.Field}
  {g : Footer.RowGroup} {rs : Rows fs}

/-- Dispatch each source column independently before assembling typed rows. -/
theorem scanGroup_wire (w : GroupWire l s start fs g rs) (pos : 0 < fs.length)
    (arity : fs.length = g.columns.length) (nonneg : 0 ≤ g.numRows)
    (size : g.numRows.toNat ≤ l.plain.groups.maxRows)
    (budget : g.numRows.toNat * fs.length ≤ l.plain.groups.maxCells) :
    rs.length = g.numRows.toNat ∧
      ∃ batch, Internal.scanGroup l s start fs g = .ok batch ∧
        batch.columns.map Prod.fst = fs ∧ batch.rows = rs.map List.ofFn ∧
        batch.rows.mapM (Internal.typedRow (ToIpc.schema fs)) = .ok rs :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.group w pos arity nonneg size budget

variable (f : File l)

/-- The group and file counts follow from the column witnesses and footer. -/
theorem File.counts :
    f.parts.map List.length = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.parts.flatten.length : Int) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.counts f

/-- Opening and exhausting the original footer indices yields exactly the
independent group lists. The physical IPC descriptor includes nullability. -/
theorem File.readGroups (fits : f.Fits) :
    let decode := Internal.decodeGroup l (ToIpc.schema f.fields) f.fields
    ∃ sn, Snapshot.check (Failure := Error) l.plain.snapshot f.bytes = .ok sn ∧
      sn.bytes = f.bytes ∧ sn.footer = f.footer ∧ sn.metadata = f.metadata ∧
      ToIpc.openSource l (f.fields.map ToIpc.ipcField) f.bytes = .ok ⟨sn, f.fields, decode⟩ ∧
      (List.range sn.groupCount).mapM (sn.readGroup decode) = .ok f.parts :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.source f fits

/-- The unprojected source emits one batch per group and collects the
independent table through EOS. -/
theorem File.readAll_eos (fits : f.Fits) :
    readAll l (ToIpc.schema f.fields) f.bytes =
      .ok ⟨ToIpc.schema f.fields, ⟨f.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l (ToIpc.schema f.fields) f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.events f fits

/-- The actual opt-in converter passes the full ordered schema and group
inputs to the primitive writer, preserving any writer refusal. -/
theorem File.convert_eq (fits : f.Fits) (ipc : Arrow.ObservationLimits) :
    ToIpc.convert l ipc (f.fields.map ToIpc.ipcField) f.bytes =
      (Arrow.StreamWriter.emit ipc (f.fields.map ToIpc.ipcField)
        (f.parts.map (ToIpc.batchInput f.fields))).mapError ToIpc.Error.writer :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.convert f fits ipc

/-- Only writer admission remains for conversion and exact native readback. -/
theorem File.readback (fits : f.Fits) {ipc : Arrow.ObservationLimits} {output : KBytes}
    (written : Arrow.StreamWriter.emit ipc (f.fields.map ToIpc.ipcField)
      (f.parts.map (ToIpc.batchInput f.fields)) = .ok output) :
    ToIpc.convert l ipc (f.fields.map ToIpc.ipcField) f.bytes = .ok output ∧
      ∃ stream, Arrow.readStream ipc.ipc output = .ok stream ∧
        stream.fields = f.fields.map ToIpc.ipcField ∧
        stream.batches.map (·.metadata.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
        Arrow.readRows ipc output = .ok ⟨stream.fields, f.parts.map (ToIpc.ipcRows f.fields)⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.readback f fits written

/-- Logical projection and filtering act on the independent table after
every physical column has been read. -/
theorem File.scan (fits : f.Fits)
    (q : (s : Scan.Schema String Unit) → Scan.Projection s)
    (keep : (s : Scan.Schema String Unit) → Scan.Predicate s FlatInt32.Cell) :
    ((readAll l (ToIpc.schema f.fields) f.bytes).scan q keep).collect =
      .ok ⟨⟨(q f.denote.schema).schema, (q f.denote.schema).scan (keep f.denote.schema) f.denote.rows⟩, .eos⟩ := by
  rw [Arrow.Events.EventStream.collect_scan, (f.readAll_eos fits).2]
  rfl

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed
