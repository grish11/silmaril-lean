module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Defs
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Slots
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import Silmaril.Formats.Arrow.Events.Thms
import Silmaril.Semantics.Relational.Table.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc (columns)
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection (Selection request fields wire cells observe)
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
open DictionaryChunk.V2.Snappy.Scanner (Budget)
open WholeFile.Ordered.V2Plain hiding File
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit emit_wire Readback)
open Arrow.RecursiveSchema.Stream.Events (signature untypeRow)
open Arrow.RecursiveSchema.Binary.Stream.Events (eraseBatch)

variable {l : Limits} {cap : Budget} {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

public theorem scanned_source (file : File l) (fits : file.Fits cap) (select : Selection) (keep : Predicate) :
    let s := ToIpc.schema file.fields
    let q := select s
    let events := (V2.Codec.WithPlain.readAll l cap file.bytes).scan select keep
    events = .ok ⟨q.schema, ⟨file.parts.map (fun rs => AlignedColumns.ofRows (q.scan (keep s) rs)), .eos⟩⟩ ∧
    events.collect = .ok ⟨⟨q.schema, q.scan (keep s) file.denote.rows⟩, .eos⟩ := by
  obtain ⟨events, table⟩ := file.readAll_eos fits
  constructor
  · simp [Arrow.Events.EventStream.scan, events, Except.map, Arrow.Events.Trace.scan,
      List.map_map, Function.comp_def, AlignedColumns.toRows_ofRows]
  · rw [Arrow.Events.EventStream.collect_scan, table]; rfl

public theorem convert_true (s : Bytes) (select : Selection) :
    convert l cap ipc s select (fun _ _ => some true) = Ipc.Projection.convert l cap ipc s select := by
  have all (fs : List FlatScan.Field) (rs : V2.Rows fs) : Scan.select (fun _ => some true) rs = rs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [convert, Ipc.Projection.convert, Scan.Projection.scan, all]

public theorem convert_eq (file : File l) (fits : file.Fits cap) (select : Selection) (keep : Predicate) :
    let s := ToIpc.schema file.fields
    let q := select s
    convert l cap ipc file.bytes select keep =
      (emit ipc (Ipc.schema (fields file.fields q))
        (file.parts.map fun rs => observe (q.scan (keep s) rs))).mapError .writer := by
  obtain ⟨sn, _, _, _, _, opened, groups⟩ := file.readGroups fits
  simp [convert, opened, groups, Except.mapError, Bind.bind, Except.bind]

public theorem first_error {s : Bytes} {sn : Snapshot.Checked} {fs : List FlatScan.Field}
    {before after : List Nat} {i : Nat} {parts : List (V2.Rows fs)} {e : Snapshot.Error V2.Codec.WithPlain.Error}
    (opened : V2.Snappy.openFile l s = .ok (sn, fs))
    (split : List.range sn.groupCount = before ++ i :: after)
    (earlier : before.mapM (sn.readGroup (decodeGroup l cap fs)) = .ok parts)
    (failed : sn.readGroup (decodeGroup l cap fs) i = .error e) (select : Selection) (keep : Predicate) :
    let q := select (ToIpc.schema fs)
    convert l cap ipc s select keep = .error (.source e) ∧
    (V2.Codec.WithPlain.readAll l cap s).scan select keep =
      .ok ⟨q.schema, ⟨parts.map (fun rs => AlignedColumns.ofRows (q.scan (keep _) rs)), .readError e⟩⟩ := by
  constructor
  · simp [convert, opened, split, List.mapM_append, earlier, List.mapM_cons, failed,
      Except.mapError, Bind.bind, Except.bind]
  · rw [readAll_first_error opened split earlier failed]
    simp [Arrow.Events.EventStream.scan, Except.map, Arrow.Events.Trace.scan,
      List.map_map, Function.comp_def, AlignedColumns.toRows_ofRows]

private theorem admitted (file : File l) (q : Scan.Projection (ToIpc.schema file.fields)) (keep : Predicate)
    (output : Binary.Writer.Bounds ipc (request q) ((retained keep file.parts).map (columns file.fields))) :
    emit ipc (Ipc.schema (fields file.fields q)) (file.parts.map fun rs => observe (q.scan (keep _) rs)) =
      .ok (wire q (retained keep file.parts)) := by
  have slots : ∀ g ∈ (retained keep file.parts).map (columns file.fields), Binary.RequiredSlots (request q) g := by
    intro g mem j req x hx
    obtain ⟨_, selected, rfl⟩ := List.mem_map.mp mem
    obtain ⟨rs, original, rfl⟩ := List.mem_map.mp selected
    obtain ⟨r, matched, rfl⟩ := List.mem_map.mp hx
    exact required file _ (List.mem_map_of_mem original) (q.index j) req _
      (List.mem_map_of_mem (List.mem_filter.mp matched).1)
  have written := Binary.Readback.emit_groups (request q) slots output
  simpa only [Projection.descriptor, List.map_map, Function.comp_def, Projection.group, wire, retained,
    Scan.Projection.scan] using written

public theorem complete (file : File l) (fits : file.Fits cap) (select : Selection) (keep : Predicate)
    (output : Binary.Writer.Bounds ipc (request (select (ToIpc.schema file.fields)))
      ((retained keep file.parts).map (columns file.fields))) :
    let s := ToIpc.schema file.fields
    let q := select s
    let bytes := wire q (retained keep file.parts)
    let schema := Ipc.schema (fields file.fields q)
    let batches := file.parts.map fun rs => observe (q.scan (keep s) rs)
    convert l cap ipc file.bytes select keep = .ok bytes ∧ Readback ipc schema batches bytes ∧
    ∃ events, Arrow.RecursiveSchema.Binary.Stream.Events.read ipc bytes = .ok events ∧
      events.1 = signature schema.fields ∧ events.2.batches.map eraseBatch = batches ∧
      events.2.batches.length = file.metadata.rowGroups.length ∧
      events.2.batches.map (·.rowCount) = (retained keep file.parts).map List.length ∧
      events.2.rows.map untypeRow = (q.scan (keep s) file.denote.rows).map cells ∧ events.2.termination = .eos := by
  have written := admitted file _ keep output
  have back := (emit_wire written).2
  obtain ⟨events, read, desc, bs, eos⟩ := Projection.typed_events back
  refine ⟨by rw [convert_eq file fits select keep, written]; rfl, back, events, read, desc, bs, ?_, ?_, ?_, eos⟩
  · simpa [file.ordered.length_eq] using congrArg List.length bs
  · have counts := congrArg (List.map (fun b : Arrow.RecursiveSchema.Binary.Rows.Observation => b.rowCount)) bs
    simpa only [List.map_map, Function.comp_def, eraseBatch, Arrow.RecursiveSchema.Stream.Events.eraseBatchWith,
      observe, Scan.Projection.scan, Scan.Projection.project, List.length_map, retained] using counts
  · have flat := congrArg (List.flatMap (fun b : Arrow.RecursiveSchema.Binary.Rows.Observation => b.rows)) bs
    simp only [Arrow.Events.Trace.rows, eraseBatch, Arrow.RecursiveSchema.Stream.Events.eraseBatchWith,
      List.flatMap, V2.Codec.WithPlain.File.denote, observe, Scan.Projection.scan, Scan.select, Scan.Projection.project,
      List.map_flatten, List.filter_flatten, List.map_map, Function.comp_def] at flat ⊢
    exact flat

public theorem empty_at {fs : List FlatScan.Field} (q : Scan.Projection (ToIpc.schema fs))
    (pred : Scan.Predicate (ToIpc.schema fs) Snapshot.FlatInt32.Cell) (parts : List (V2.Rows fs))
    {i : Nat} {rs : V2.Rows fs} (found : parts[i]? = some rs)
    (noMatch : ∀ r ∈ rs, pred r ≠ some true) :
    (parts.map fun rows => observe (q.scan pred rows))[i]? = some ⟨0, []⟩ := by
  have empty : Scan.select pred rs = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have drop := noMatch r hr
    cases h : pred r <;> simp_all
  simp [found, Scan.Projection.scan, empty, Scan.Projection.project, observe]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
