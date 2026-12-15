module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Bounds

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter

open Silmaril.Relational
open Projection (Selection request fields cells observe)
open DictionaryChunk.V2.Snappy.Scanner (Budget)
open WholeFile.Ordered.V2Plain hiding File
open Binary.Writer (schemaSize)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback)
open Arrow.RecursiveSchema.Stream.Events (signature untypeRow)
open Arrow.RecursiveSchema.Binary.Stream.Events (eraseBatch)

variable {l : Limits} {cap : Budget} {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

/-- Full-row predicates can refer to omitted positions. The events preserve
group order, while collection observes just the scan of the ordered table and EOS. -/
theorem scanned_source (file : File l) (fits : file.Fits cap) (select : Selection) (keep : Predicate) :
    let s := ToIpc.schema file.fields
    let q := select s
    let events := (WithPlain.readAll l cap file.bytes).scan select keep
    events = .ok ⟨q.schema, ⟨file.parts.map (fun rs => AlignedColumns.ofRows (q.scan (keep s) rs)), .eos⟩⟩ ∧
    events.collect = .ok ⟨⟨q.schema, q.scan (keep s) file.denote.rows⟩, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.scanned_source file fits select keep

/-- Even an empty input group or a group with only false or unknown
results occupies its original position in the batch list of convert_complete. -/
theorem empty_at {fs : List FlatScan.Field} (q : Scan.Projection (ToIpc.schema fs))
    (pred : Scan.Predicate (ToIpc.schema fs) FlatInt32.Cell) (parts : List (V2.Rows fs))
    {i : Nat} {rs : V2.Rows fs} (found : parts[i]? = some rs)
    (noMatch : ∀ r ∈ rs, pred r ≠ some true) :
    (parts.map fun rows => observe (q.scan pred rows))[i]? = some ⟨0, []⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.empty_at q pred parts found noMatch

/-- The independent writer bounds for any INT32 groups reduce to numeric
gates on selected fields and group lengths. Apply this to the retained rows. -/
theorem bounds_iff {fs : List FlatScan.Field} (q : Scan.Projection (ToIpc.schema fs)) (parts : List (V2.Rows fs)) :
    Binary.Writer.Bounds ipc (request q) (parts.map (columns fs)) ↔
    parts.length ≤ ipc.schema.ipc.batches ∧ q.width ≤ ipc.schema.ipc.fields ∧
    (0 < q.width → 0 < ipc.schema.depth) ∧
    schemaSize (request q) ≤ ipc.schema.ipc.metadataBytes ∧ schemaSize (request q) < 2^31 ∧
    ∀ n ∈ parts.map List.length,
      n ≤ ipc.schema.ipc.rows ∧ n < 2^63 ∧ q.width * n ≤ ipc.slots ∧
      recordMetadataBytes q.width ≤ ipc.schema.ipc.metadataBytes ∧ recordMetadataBytes q.width < 2^31 ∧
      bodyBytes q.width n ≤ ipc.schema.ipc.bodyBytes ∧ bodyBytes q.width n < 2^63 :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.bounds_iff q parts

/-- The same request under the original bounds always fits after filtering.
Metadata sizes are unchanged and padded INT32 bodies cannot grow. -/
theorem bounds_retained {fs : List FlatScan.Field} (q : Scan.Projection (ToIpc.schema fs)) (parts : List (V2.Rows fs))
    (keep : Predicate)
    (b : Binary.Writer.Bounds ipc (request q) (parts.map (columns fs))) :
    Binary.Writer.Bounds ipc (request q) ((retained keep parts).map (columns fs)) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.bounds_retained q parts keep b

/-- Keeping every row agrees with the original projected converter, including errors. -/
theorem convert_true (s : Bytes) (select : Selection) :
    convert l cap ipc s select (fun _ _ => some true) = Ipc.Projection.convert l cap ipc s select :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.convert_true s select

/-- On source admission, every native writer refusal is preserved. -/
theorem convert_eq (file : File l) (fits : file.Fits cap) (select : Selection) (keep : Predicate) :
    let s := ToIpc.schema file.fields
    let q := select s
    convert l cap ipc file.bytes select keep =
      (emit ipc (Ipc.schema (fields file.fields q))
        (file.parts.map fun rs => observe (q.scan (keep s) rs))).mapError .writer :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.convert_eq file fits select keep

/-- Exact independent bytes, native readback and typed events for the scan.
The batch list preserves one record per original group, including zero matches.
Its flattened rows agree with filtering then projecting the independent table. -/
theorem convert_complete (file : File l) (fits : file.Fits cap) (select : Selection) (keep : Predicate)
    (output : Binary.Writer.Bounds ipc (request (select (ToIpc.schema file.fields)))
      ((retained keep file.parts).map (columns file.fields))) :
    let s := ToIpc.schema file.fields
    let q := select s
    let bytes := Projection.wire q (retained keep file.parts)
    let schema := Ipc.schema (fields file.fields q)
    let batches := file.parts.map fun rs => observe (q.scan (keep s) rs)
    convert l cap ipc file.bytes select keep = .ok bytes ∧ Readback ipc schema batches bytes ∧
    ∃ events, Arrow.RecursiveSchema.Binary.Stream.Events.read ipc bytes = .ok events ∧
      events.1 = signature schema.fields ∧ events.2.batches.map eraseBatch = batches ∧
      events.2.batches.length = file.metadata.rowGroups.length ∧
      events.2.batches.map (·.rowCount) = (retained keep file.parts).map List.length ∧
      events.2.rows.map untypeRow = (q.scan (keep s) file.denote.rows).map cells ∧ events.2.termination = .eos :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.complete file fits select keep output

/-- Bounds for the same projection without filtering suffice for every predicate. -/
theorem convert_of_projection_bounds (file : File l) (fits : file.Fits cap) (select : Selection) (keep : Predicate)
    (output : Binary.Writer.Bounds ipc (request (select (ToIpc.schema file.fields)))
      (file.parts.map (columns file.fields))) :
    convert l cap ipc file.bytes select keep =
      .ok (Projection.wire (select (ToIpc.schema file.fields)) (retained keep file.parts)) :=
  (convert_complete file fits select keep (bounds_retained _ _ keep output)).1

/-- The logical scan retains the filtered complete prefix and the indexed
error. Conversion returns the source error even if no rows or columns are wanted. -/
theorem convert_first_error {s : Bytes} {sn : Snapshot.Checked} {fs : List FlatScan.Field}
    {before after : List Nat} {i : Nat} {parts : List (V2.Rows fs)} {e : Snapshot.Error WithPlain.Error}
    (opened : V2.Snappy.openFile l s = .ok (sn, fs))
    (split : List.range sn.groupCount = before ++ i :: after)
    (earlier : before.mapM (sn.readGroup (decodeGroup l cap fs)) = .ok parts)
    (failed : sn.readGroup (decodeGroup l cap fs) i = .error e) (select : Selection) (keep : Predicate) :
    let q := select (ToIpc.schema fs)
    convert l cap ipc s select keep = .error (.source e) ∧
    (WithPlain.readAll l cap s).scan select keep =
      .ok ⟨q.schema, ⟨parts.map (fun rs => AlignedColumns.ofRows (q.scan (keep (ToIpc.schema fs)) rs)), .readError e⟩⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.first_error opened split earlier failed select keep

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
