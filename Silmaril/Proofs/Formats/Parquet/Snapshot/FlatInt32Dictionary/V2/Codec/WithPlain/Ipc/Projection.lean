module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Slots
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms
import Silmaril.Formats.Arrow.Events.Thms
import Silmaril.Semantics.Relational.Table.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc (columns)
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection
open DictionaryChunk.V2.Snappy.Scanner (Budget)
open WholeFile.Ordered.V2Plain hiding File
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit emit_wire Readback)
open Arrow.RecursiveSchema.Stream.Events (signature untypeRow)
open Arrow.RecursiveSchema.Binary.Stream.Events (eraseBatch)

variable {l : Limits} {cap : Budget} {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

private theorem descriptor (fs : List FlatScan.Field) (q : Scan.Projection (ToIpc.schema fs)) :
    Binary.schema (request q) = Ipc.schema (fields fs q) := by
  unfold Binary.schema Ipc.schema fields
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext j
  change Binary.field (fs[(q.index j).val].name, .int32 (Ipc.layout fs[(q.index j).val].layout)) =
    .node fs[(q.index j).val].name (fs[(q.index j).val].layout == .optional) (.wire .int32) []
  cases fs[(q.index j).val].layout <;> rfl

private theorem group (fs : List FlatScan.Field) (q : Scan.Projection (ToIpc.schema fs)) (rs : V2.Rows fs) :
    Binary.batch (request q) (columns fs rs) = observe (q.project rs) := by
  let physicalRows : Scan.Table (Ipc.physical fs) WholeFile.Value := rs
  have same : (columns fs rs).toRows = physicalRows := AlignedColumns.toRows_ofRows physicalRows
  unfold Binary.batch
  rw [same]
  simp only [observe, Scan.Projection.project, List.length_map, List.map_map]
  rfl

public theorem projected_source (file : File l) (fits : file.Fits cap) (select : Selection) :
    let q := select (ToIpc.schema file.fields)
    let events := (V2.Codec.WithPlain.readAll l cap file.bytes).scan select (fun _ _ => some true)
    events = .ok ⟨q.schema, ⟨file.parts.map (fun rs => AlignedColumns.ofRows (q.project rs)), .eos⟩⟩ ∧
    events.collect = .ok ⟨⟨q.schema, q.project file.denote.rows⟩, .eos⟩ := by
  obtain ⟨events, table⟩ := file.readAll_eos fits
  have keep (rs : V2.Rows file.fields) : Scan.select (fun _ => some true) rs = rs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  constructor
  · simp [Arrow.Events.EventStream.scan, events, Except.map, Arrow.Events.Trace.scan, Scan.Projection.scan,
      keep, List.map_map, Function.comp_def, AlignedColumns.toRows_ofRows]
  · rw [Arrow.Events.EventStream.collect_scan, table]
    simp [Except.map, Scan.Projection.scan, keep, V2.Codec.WithPlain.File.denote]

public theorem convert_eq (file : File l) (fits : file.Fits cap) (select : Selection) :
    let q := select (ToIpc.schema file.fields)
    convert l cap ipc file.bytes select =
      (emit ipc (Ipc.schema (fields file.fields q)) (file.parts.map fun rs => observe (q.project rs))).mapError .writer := by
  obtain ⟨sn, _, _, _, _, opened, groups⟩ := file.readGroups fits
  simp [convert, opened, groups, Except.mapError, Bind.bind, Except.bind]

private theorem admitted (file : File l) (q : Scan.Projection (ToIpc.schema file.fields))
    (output : Binary.Writer.Bounds ipc (request q) (file.parts.map (columns file.fields))) :
    emit ipc (Ipc.schema (fields file.fields q)) (file.parts.map fun rs => observe (q.project rs)) =
      .ok (wire q file.parts) := by
  have slots : ∀ g ∈ file.parts.map (columns file.fields), Binary.RequiredSlots (request q) g :=
    fun g mem j => required file g mem (q.index j)
  have written := Binary.Readback.emit_groups (request q) slots output
  simpa only [descriptor, List.map_map, Function.comp_def, group, wire] using written

public theorem first_error {s : Bytes} {sn : Snapshot.Checked} {fs : List FlatScan.Field}
    {before after : List Nat} {i : Nat} {parts : List (V2.Rows fs)} {e : Snapshot.Error V2.Codec.WithPlain.Error}
    (opened : V2.Snappy.openFile l s = .ok (sn, fs))
    (split : List.range sn.groupCount = before ++ i :: after)
    (earlier : before.mapM (sn.readGroup (decodeGroup l cap fs)) = .ok parts)
    (failed : sn.readGroup (decodeGroup l cap fs) i = .error e) (select : Selection) :
    convert l cap ipc s select = .error (.source e) := by
  simp [convert, opened, split, List.mapM_append, earlier, List.mapM_cons, failed,
    Except.mapError, Bind.bind, Except.bind]

private theorem typed_events {bytes : KBytes} {schema : Arrow.RecursiveSchema.Binary.Schema}
    {bs : List Arrow.RecursiveSchema.Binary.Rows.Observation} (h : Readback ipc schema bs bytes) :
    ∃ events, Arrow.RecursiveSchema.Binary.Stream.Events.read ipc bytes = .ok events ∧
      events.1 = signature schema.fields ∧ events.2.batches.map eraseBatch = bs ∧
      events.2.termination = .eos := by
  obtain ⟨tr, _, read, valid, desc, batches, eos, _⟩ := h.result
  have opened := (Arrow.RecursiveSchema.Binary.Stream.read_iff.mp read).1
  let events := Arrow.RecursiveSchema.Binary.Stream.Events.ofTrace tr valid
  refine ⟨⟨signature tr.schema.fields, events⟩, ?_, congrArg (fun s => signature s.fields) desc, ?_, ?_⟩
  · unfold Arrow.RecursiveSchema.Binary.Stream.Events.read
    split
    · rename_i error h
      cases h.symm.trans opened
    · rename_i source h
      cases Except.ok.inj (h.symm.trans opened)
      rfl
  · rw [← batches]
    simp only [events, Arrow.RecursiveSchema.Binary.Stream.Events.ofTrace, List.map_map]
    rw [← List.attach_map_val (l := tr.batches)]
    apply List.map_congr_left
    intro record _
    obtain ⟨_, _, _, _, physical, same⟩ := valid.chain.record_of_mem record.property
    have count : record.val.observed.rows.length = record.val.observed.rowCount := by
      rw [same]
      exact physical.count
    exact Arrow.RecursiveSchema.Stream.Events.eraseBatchWith_ofBatchWith _ _ _ count
  · simp [events, Arrow.RecursiveSchema.Binary.Stream.Events.ofTrace, eos, Arrow.RecursiveSchema.Stream.Events.terminal]

public theorem complete (file : File l) (fits : file.Fits cap) (select : Selection)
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
      events.2.rows.map untypeRow = (q.project file.denote.rows).map cells ∧ events.2.termination = .eos := by
  have written := admitted file _ output
  have back := (emit_wire written).2
  obtain ⟨events, read, desc, bs, eos⟩ := typed_events back
  refine ⟨by rw [convert_eq file fits select, written]; rfl, back, events, read, desc, bs, ?_, ?_, eos⟩
  · rw [← file.counts.1]
    have counts := congrArg (List.map (fun b : Arrow.RecursiveSchema.Binary.Rows.Observation => b.rowCount)) bs
    simpa only [List.map_map, Function.comp_def, eraseBatch, Arrow.RecursiveSchema.Stream.Events.eraseBatchWith,
      observe, Scan.Projection.project, List.length_map] using counts
  · have flat := congrArg (List.flatMap (fun b : Arrow.RecursiveSchema.Binary.Rows.Observation => b.rows)) bs
    simp only [Arrow.Events.Trace.rows, eraseBatch, Arrow.RecursiveSchema.Stream.Events.eraseBatchWith,
      List.flatMap, V2.Codec.WithPlain.File.denote, observe, Scan.Projection.project,
      List.map_flatten, List.map_map, Function.comp_def] at flat ⊢
    exact flat

public theorem arrow_projection (fs : List FlatScan.Field) (q : Scan.Projection (ToIpc.schema fs))
    (rs : V2.Rows fs) :
    (Ipc.schema (fields fs q)).fields = List.ofFn (fun i => ((view q).schema.kind i).2) ∧
    observe (q.project rs) = Arrow.RecursiveSchema.Stream.Events.projectObservation (view q) (Ipc.batch fs rs) := by
  constructor
  · simp [fields, Ipc.schema, view, Scan.Projection.schema, signature, List.map_ofFn, Function.comp_def]
  · simp only [observe, Scan.Projection.project, List.length_map, List.map_map, Function.comp_def,
      Arrow.RecursiveSchema.Stream.Events.projectObservation, Ipc.batch]
    congr 1
    apply List.map_congr_left
    intro r _
    unfold cells Arrow.RecursiveSchema.Stream.Events.projectCells
    congr 1
    funext i
    have h : (q.index i).val < fs.length := (q.index i).isLt
    simp [view, Ipc.row, h]
    rfl

public theorem convert_id (s : Bytes) :
    convert l cap ipc s Scan.Projection.id = Ipc.convert l cap ipc s := by
  have desc (fs : List FlatScan.Field) : Ipc.schema (fields fs (.id _)) = Ipc.schema fs :=
    (descriptor fs (.id _)).symm.trans (Ipc.descriptor fs)
  have obs (fs : List FlatScan.Field) (rs : V2.Rows fs) :
      observe ((Scan.Projection.id (ToIpc.schema fs)).project rs) = Ipc.batch fs rs :=
    (group fs (.id _) rs).symm.trans (Ipc.group fs rs)
  simp only [convert, Ipc.convert, desc, obs]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection
