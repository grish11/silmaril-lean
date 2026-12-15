module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Extent
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Slots
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Stream

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc

open Silmaril.Relational
open DictionaryChunk.V2.Snappy.Scanner (Budget)
open Arrow.RecursiveSchema.Binary.Stream (read TraceWire)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit)

variable {l : Limits} {cap : Budget} {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

/-- Required presence follows from each original data page, independently
of the chunk reader and of the particular dictionary. -/
theorem required_present {chunk : Chunk} {s : Bytes} {footerStart n : Nat} {f : FlatScan.Field}
    {m : Footer.ColumnMetadata} (w : chunk.Wire l s footerStart f n m) (req : f.layout = .required)
    {x : Option Int32} (mem : x ∈ chunk.slots) : x.isSome :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.present w req mem

/-- Every original leaf position exists in every output row. The inner
option preserves nulls and signed INT32 values. -/
theorem batch_column (fs : List FlatScan.Field) (rs : V2.Rows fs) (i : Fin fs.length) :
    (batch fs rs).rows.map (·[i.val]?) =
      rs.map (fun r => some ((r i).map Arrow.RecursiveSchema.Binary.Rows.Value.int32)) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.batch_column fs rs i

/-- After source admission, the converter preserves the checked writer
result on the independent inputs, including every refusal. -/
theorem convert_eq (file : File l) (fits : file.Fits cap) :
    convert l cap ipc file.bytes =
      (emit ipc (schema file.fields) (file.parts.map (batch file.fields))).mapError .writer :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.convert_eq file fits

/-- Descriptor and footer row counts suffice for the numeric IPC checks.
No extra premise on required fields or file layout is needed. -/
theorem writer_admitted (file : File l)
    (output : Bounds ipc file.fields (file.metadata.rowGroups.map (·.numRows.toNat))) :
    emit ipc (schema file.fields) (file.parts.map (batch file.fields)) = .ok (wire file.fields file.parts) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.admitted file output

/-- The full stream length including all envelopes and EOS follows from the
names, number of fields and footer row counts. -/
theorem wire_length (file : File l)
    (output : Bounds ipc file.fields (file.metadata.rowGroups.map (·.numRows.toNat))) :
    (wire file.fields file.parts).len = streamBytes file.fields (file.metadata.rowGroups.map (·.numRows.toNat)) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.extent file output

/-- The original bytes reach source EOS and convert to independent V5 bytes.
Strict native IPC readback gives the physical names and nullability, all
original batch cuts and the mapped ordered table, through the final EOS. -/
theorem convert_complete (file : File l) (fits : file.Fits cap)
    (output : Bounds ipc file.fields (file.metadata.rowGroups.map (·.numRows.toNat))) :
    let bytes := wire file.fields file.parts
    convert l cap ipc file.bytes = .ok bytes ∧
    WithPlain.readAll l cap file.bytes =
      .ok ⟨ToIpc.schema file.fields, ⟨file.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (WithPlain.readAll l cap file.bytes).collect = .ok ⟨file.denote, .eos⟩ ∧
    ∃ trace offset, read ipc bytes = .ok trace ∧ TraceWire ipc bytes trace ∧
      trace.schema = schema file.fields ∧ trace.batches.map (·.observed) = file.parts.map (batch file.fields) ∧
      trace.batches.map (·.observed.rowCount) = file.metadata.rowGroups.map (·.numRows.toNat) ∧
      trace.batches.flatMap (·.observed.rows) = file.denote.rows.map (row file.fields) ∧
      trace.terminal = .eos file.metadata.rowGroups.length offset ∧ offset + 8 = bytes.len :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.complete file fits output

/-- The source exposes the complete earlier groups. Conversion returns
the first indexed source error without emitting a partial stream. -/
theorem convert_first_error {s : Bytes} {sn : Snapshot.Checked} {fs : List FlatScan.Field}
    {before after : List Nat} {i : Nat} {parts : List (V2.Rows fs)} {e : Snapshot.Error WithPlain.Error}
    (opened : V2.Snappy.openFile l s = .ok (sn, fs))
    (split : List.range sn.groupCount = before ++ i :: after)
    (earlier : before.mapM (sn.readGroup (decodeGroup l cap fs)) = .ok parts)
    (failed : sn.readGroup (decodeGroup l cap fs) i = .error e) :
    convert l cap ipc s = .error (.source e) ∧
    WithPlain.readAll l cap s = .ok ⟨ToIpc.schema fs, ⟨parts.map AlignedColumns.ofRows, .readError e⟩⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.first_error opened split earlier failed

/-- Too many original groups fail instead of being combined or dropped. -/
theorem convert_batch_limit (file : File l) (fits : file.Fits cap)
    (short : ipc.schema.ipc.batches < file.metadata.rowGroups.length) :
    convert l cap ipc file.bytes =
      .error (.writer (.batchLimit file.metadata.rowGroups.length ipc.schema.ipc.batches)) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.batch_limit file fits short

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
