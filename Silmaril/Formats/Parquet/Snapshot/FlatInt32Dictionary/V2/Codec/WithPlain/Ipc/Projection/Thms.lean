module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection

open Silmaril.Relational
open DictionaryChunk.V2.Snappy.Scanner (Budget)
open WholeFile.Ordered.V2Plain hiding File
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback)
open Arrow.RecursiveSchema.Stream.Events (signature untypeRow)
open Arrow.RecursiveSchema.Binary.Stream.Events (eraseBatch)

variable {l : Limits} {cap : Budget} {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

/-- Identity reproduces the full-width converter on all inputs, including errors. -/
theorem convert_id (s : Bytes) :
    convert l cap ipc s Scan.Projection.id = Ipc.convert l cap ipc s :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.convert_id s

/-- The selected declarations and cells agree with positional Arrow Events
projection of each original batch. No full-width IPC stream is needed. -/
theorem arrow_projection (fs : List FlatScan.Field) (q : Scan.Projection (ToIpc.schema fs))
    (rs : V2.Rows fs) :
    (Ipc.schema (fields fs q)).fields = List.ofFn (fun i => ((view q).schema.kind i).2) ∧
    observe (q.project rs) = Arrow.RecursiveSchema.Stream.Events.projectObservation (view q) (Ipc.batch fs rs) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.arrow_projection fs q rs

/-- The shared logical scan with a constantly true predicate retains each
group. Collection gives the same scan of the independent ordered table. -/
theorem projected_source (file : File l) (fits : file.Fits cap) (select : Selection) :
    let q := select (ToIpc.schema file.fields)
    let events := (WithPlain.readAll l cap file.bytes).scan select (fun _ _ => some true)
    events = .ok ⟨q.schema, ⟨file.parts.map (fun rs => AlignedColumns.ofRows (q.project rs)), .eos⟩⟩ ∧
    events.collect = .ok ⟨⟨q.schema, q.project file.denote.rows⟩, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.projected_source file fits select

/-- On source admission the result includes every native writer refusal. -/
theorem convert_eq (file : File l) (fits : file.Fits cap) (select : Selection) :
    let q := select (ToIpc.schema file.fields)
    convert l cap ipc file.bytes select =
      (emit ipc (Ipc.schema (fields file.fields q)) (file.parts.map fun rs => observe (q.project rs))).mapError .writer :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.convert_eq file fits select

/-- Only the requested positions count against the IPC bounds. Native
readback and typed Arrow Events preserve all declarations, slots, cuts and EOS.
Erasing the cell typing proofs and flattening gives the projected table. -/
theorem convert_complete (file : File l) (fits : file.Fits cap) (select : Selection)
    (output : Binary.Writer.Bounds ipc (request (select (ToIpc.schema file.fields)))
      (file.parts.map (columns file.fields))) :
    let q := select (ToIpc.schema file.fields)
    let bytes := wire q file.parts
    let schema := Ipc.schema (fields file.fields q)
    let batches := file.parts.map fun rs => observe (q.project rs)
    convert l cap ipc file.bytes select = .ok bytes ∧ Readback ipc schema batches bytes ∧
    ∃ events, Arrow.RecursiveSchema.Binary.Stream.Events.read ipc bytes = .ok events ∧
      events.1 = signature schema.fields ∧ events.2.batches.map eraseBatch = batches ∧
      events.2.batches.map (·.rowCount) = file.metadata.rowGroups.map (·.numRows.toNat) ∧
      events.2.rows.map untypeRow = (q.project file.denote.rows).map cells ∧ events.2.termination = .eos :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.complete file fits select output

/-- Failure anywhere in the original source prevents emission for every
projection, even if it omits the failing leaf. -/
theorem convert_first_error {s : Bytes} {sn : Snapshot.Checked} {fs : List FlatScan.Field}
    {before after : List Nat} {i : Nat} {parts : List (V2.Rows fs)} {e : Snapshot.Error WithPlain.Error}
    (opened : V2.Snappy.openFile l s = .ok (sn, fs))
    (split : List.range sn.groupCount = before ++ i :: after)
    (earlier : before.mapM (sn.readGroup (decodeGroup l cap fs)) = .ok parts)
    (failed : sn.readGroup (decodeGroup l cap fs) i = .error e) (select : Selection) :
    convert l cap ipc s select = .error (.source e) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.first_error opened split earlier failed select

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection
