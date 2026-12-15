module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Slots
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Bounds
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
open DictionaryChunk.V2.Snappy.Scanner (Budget)
open WholeFile.Ordered.V2Plain hiding File
open Arrow.RecursiveSchema.Binary.Stream (read TraceWire)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit emit_wire)

variable {l : Limits} {cap : Budget} {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

public theorem batch_column (fs : List FlatScan.Field) (rs : V2.Rows fs) (i : Fin fs.length) :
    (batch fs rs).rows.map (·[i.val]?) =
      rs.map (fun r => some ((r i).map Arrow.RecursiveSchema.Binary.Rows.Value.int32)) := by
  simp [batch, row, List.map_map, Function.comp_def]

public theorem convert_eq (file : File l) (fits : file.Fits cap) :
    convert l cap ipc file.bytes =
      (emit ipc (schema file.fields) (file.parts.map (batch file.fields))).mapError .writer := by
  obtain ⟨sn, _, _, _, _, opened, groups⟩ := file.readGroups fits
  simp [convert, opened, groups, Except.mapError, Bind.bind, Except.bind]

public theorem admitted (file : File l)
    (output : Bounds ipc file.fields (file.metadata.rowGroups.map (·.numRows.toNat))) :
    emit ipc (schema file.fields) (file.parts.map (batch file.fields)) = .ok (wire file.fields file.parts) := by
  have caps := bounds (file.counts.1.symm ▸ output)
  have written := Binary.Readback.emit_groups (identity file.fields) (required file) caps
  simpa only [descriptor, List.map_map, Function.comp_def, group, wire] using written

public theorem complete (file : File l) (fits : file.Fits cap)
    (output : Bounds ipc file.fields (file.metadata.rowGroups.map (·.numRows.toNat))) :
    let bytes := wire file.fields file.parts
    convert l cap ipc file.bytes = .ok bytes ∧
    V2.Codec.WithPlain.readAll l cap file.bytes =
      .ok ⟨ToIpc.schema file.fields, ⟨file.parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (V2.Codec.WithPlain.readAll l cap file.bytes).collect = .ok ⟨file.denote, .eos⟩ ∧
    ∃ trace offset, read ipc bytes = .ok trace ∧ TraceWire ipc bytes trace ∧
      trace.schema = schema file.fields ∧ trace.batches.map (·.observed) = file.parts.map (batch file.fields) ∧
      trace.batches.map (·.observed.rowCount) = file.metadata.rowGroups.map (·.numRows.toNat) ∧
      trace.batches.flatMap (·.observed.rows) = file.denote.rows.map (row file.fields) ∧
      trace.terminal = .eos file.metadata.rowGroups.length offset ∧ offset + 8 = bytes.len := by
  have written := admitted file output
  obtain ⟨events, table⟩ := file.readAll_eos fits
  obtain ⟨trace, offset, recovered, valid, fields, batches, eos, _, size⟩ := (emit_wire written).2.result
  refine ⟨by rw [convert_eq file fits, written]; rfl, events, table, trace, offset, recovered, valid,
    fields, batches, ?_, ?_, by simpa [file.ordered.length_eq] using eos, size⟩
  · rw [← file.counts.1]
    simpa [List.map_map, Function.comp_def, batch] using
      congrArg (List.map (fun b : Arrow.RecursiveSchema.Binary.Rows.Observation => b.rowCount)) batches
  · have eq := congrArg (List.flatMap (fun b : Arrow.RecursiveSchema.Binary.Rows.Observation => b.rows)) batches
    simp only [List.flatMap, V2.Codec.WithPlain.File.denote, batch, List.map_flatten, List.map_map, Function.comp_def] at eq ⊢
    exact eq

public theorem first_error {s : Bytes} {sn : Snapshot.Checked} {fs : List FlatScan.Field}
    {before after : List Nat} {i : Nat} {parts : List (V2.Rows fs)} {e : Snapshot.Error V2.Codec.WithPlain.Error}
    (opened : V2.Snappy.openFile l s = .ok (sn, fs))
    (split : List.range sn.groupCount = before ++ i :: after)
    (earlier : before.mapM (sn.readGroup (decodeGroup l cap fs)) = .ok parts)
    (failed : sn.readGroup (decodeGroup l cap fs) i = .error e) :
    convert l cap ipc s = .error (.source e) ∧
    V2.Codec.WithPlain.readAll l cap s = .ok ⟨ToIpc.schema fs, ⟨parts.map AlignedColumns.ofRows, .readError e⟩⟩ := by
  refine ⟨?_, readAll_first_error opened split earlier failed⟩
  simp [convert, opened, split, List.mapM_append, earlier, List.mapM_cons, failed,
    Except.mapError, Bind.bind, Except.bind]

public theorem batch_limit (file : File l) (fits : file.Fits cap)
    (short : ipc.schema.ipc.batches < file.metadata.rowGroups.length) :
    convert l cap ipc file.bytes =
      .error (.writer (.batchLimit file.metadata.rowGroups.length ipc.schema.ipc.batches)) := by
  rw [convert_eq file fits]
  simp [emit, Arrow.RecursiveSchema.Binary.Stream.Writer.serialize, ← file.ordered.length_eq, short,
    Bind.bind, Except.bind, Except.mapError]
  rfl

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
