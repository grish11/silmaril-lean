module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Cursor
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Columns
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Group

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join

open Silmaril.Relational RecursiveSchema
open Tree.Occurrences (Tape width)
open Tree.Physical.Rows (Payload cells tapes)
open Tree.Physical.Rows.Events (Signature eraseBatch readProjected)
open Tree.Physical.Rows.Events.ToIpc (ipcObservation convert)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)

/-- The actual join succeeds on nonempty, unit-width flat leaves with
one typed atom per row. This includes zero rows. Its checked result
certifies the row count and exact reprojection to the original tapes. -/
theorem flat_join {widths : Array Nat} {depth budget n : Nat}
    {leaves : List (Repeated.Leaf Tree.Physical.Kind)} {ts : Array (Tape Payload)}
    (nonempty : leaves ≠ []) (single : ∀ l ∈ leaves, width widths (.leaf l) = 1) (positive : 0 < depth)
    (aligned : List.Forall₂ (Column n) leaves ts.toList) (bounded : Tree.Rows.slotCount ts ≤ budget) :
    ∃ out, Tree.Rows.joinFor cells widths budget depth (leaves.map .leaf) n ts = .ok out :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.flat_join
    nonempty single positive aligned bounded

variable {limits : Int32ByteArrayGroup.Limits} {s : Scan.Schema String WholeFile.Kind}
  {sl : Snapshot.Limits} {snapshot : Snapshot.Checked} {compiled : Tree.Physical.Compiled sl snapshot}
  {caps : Tree.Physical.Limits} {group : Nat} {g : Footer.RowGroup} {cols : Scan.Columns s WholeFile.Value}

/-- The addressed tape at each physical ordinal has the witnessed atoms. -/
theorem tape_column (input : Tree.Physical.GroupLeaves compiled caps group)
    (flat : compiled.schema.fields = Physical.Batch.fields s)
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, Physical.ColumnBounds limits caps snapshot g i.val)
    (i : Fin s.width) :
    ∃ t, (tapes input)[i.val]? = some t ∧ Column cols.rowCount (Physical.Batch.primitive s i) t ∧
      t.atoms = (cols.values i).map (Physical.atom (s.kind i).2.layout (Physical.payload (s.kind i).2)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.tape_column
    input flat groupAt wire bounds i

/-- Every decoded leaf has the group row count. The total number of
decoded slots equals the footer's declared total. -/
theorem aligned_tapes (input : Tree.Physical.GroupLeaves compiled caps group)
    (flat : compiled.schema.fields = Physical.Batch.fields s)
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, Physical.ColumnBounds limits caps snapshot g i.val) :
    List.Forall₂ (Column cols.rowCount) (List.ofFn (Physical.Batch.primitive s)) (tapes input).toList ∧
      Tree.Rows.slotCount (tapes input) = s.width * cols.rowCount ∧
      s.width * cols.rowCount = Tree.Rows.declaredSlots g :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.aligned_tapes
    input flat groupAt wire bounds

/-- Row assembly and reprojection succeed. The outer option records
presence of the column, the inner option records a nullable cell. -/
theorem group_join (input : Tree.Physical.GroupLeaves compiled caps group)
    (flat : compiled.schema.fields = Physical.Batch.fields s)
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, Physical.ColumnBounds limits caps snapshot g i.val)
    (nonempty : 0 < s.width) (depth : 0 < sl.maxSchemaDepth) :
    ∃ out, Tree.Rows.joinFor Tree.Physical.Rows.cells (Tree.Physical.Rows.schemaWidths compiled)
      caps.rows.maxSlots sl.maxSchemaDepth compiled.schema.fields input.admission.value.numRows.toNat
      (tapes input) = .ok out ∧ out.val.length = cols.rowCount ∧
      ∀ i : Fin s.width, out.val.map (·[i.val]?) =
        (cols.values i).map (fun x => some (x.map (Tree.Physical.Rows.Value.leaf ∘ Physical.payload (s.kind i).2))) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.group_join
    input flat groupAt wire bounds nonempty depth

variable {file : File limits} {opened : Tree.Physical.Source limits.snapshot file.bytes}

/-- Each original group passes the physical reader and row join.
Indexing the checked rows recovers the entire independent column. -/
theorem readGroupChecked_complete (eligible : Physical.Open.Eligible file caps)
    (flat : opened.schema.schema.fields = Physical.Batch.fields file.schema) (n : Nat) (hn : n < file.groups.length) :
    ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema caps n = .ok result ∧
      result.observation.rowCount = file.groups[n].rowCount ∧
      ∀ i : Fin file.schema.width, result.observation.rows.map (·[i.val]?) =
        (file.groups[n].values i).map
          (fun x => some (x.map (Tree.Physical.Rows.Value.leaf ∘ Physical.payload (file.schema.kind i).2))) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.readGroupChecked_complete
    eligible flat n hn

/-- Recursive opening and every group check follow from eligibility. -/
theorem open_checked (eligible : Physical.Open.Eligible file caps) :
    ∃ opened, Tree.Physical.openFile limits.snapshot file.bytes = .ok opened ∧
      opened.schema.schema.fields = Physical.Batch.fields file.schema ∧
      ∀ n < file.groups.length, ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema caps n = .ok result := by
  obtain ⟨opened, check, flat⟩ := Physical.Open.openFile_complete eligible.schema
  exact ⟨opened, check, flat, fun n hn =>
    (readGroupChecked_complete eligible flat n hn).imp fun _ h => h.1⟩

/-- Any ordered projection reaches EOS with one independent batch per
footer group. All source leaves are read before selection. -/
theorem writer_inputs (eligible : Physical.Open.Eligible file caps)
    (selection : (source : Signature) → Scan.Projection source) :
    let q := Physical.Batch.request (selection (Physical.Batch.signature file.schema))
    ∃ events, readProjected limits.snapshot caps file.bytes selection = .ok events ∧
      events.2.termination = .eos ∧ schemaOfFor events.1 = Binary.schema q ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) = file.groups.map (Binary.batch q) := by
  obtain ⟨opened, check, flat, groups⟩ := open_checked eligible
  exact Physical.Batch.writer_inputs check flat (Physical.Open.columnBounds eligible opened) groups selection

/-- Only the native Binary writer can refuse an eligible file. Its result
on the independent inputs determines the exact converter result. -/
theorem convert_eq (eligible : Physical.Open.Eligible file caps)
    (selection : (source : Signature) → Scan.Projection source) (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    let q := Physical.Batch.request (selection (Physical.Batch.signature file.schema))
    convert limits.snapshot caps ipc file.bytes selection =
      (Arrow.RecursiveSchema.Binary.Stream.Writer.emit ipc (Binary.schema q) (file.groups.map (Binary.batch q))).mapError
        Tree.Physical.Rows.Events.ToIpc.Error.writer := by
  obtain ⟨opened, check, flat, groups⟩ := open_checked eligible
  exact Physical.Batch.convert_eq check flat (Physical.Open.columnBounds eligible opened) groups selection ipc

/-- Even an empty request emits one input batch per footer group.
A smaller IPC batch budget therefore always refuses the conversion. -/
theorem batch_limit (eligible : Physical.Open.Eligible file caps)
    (selection : (source : Signature) → Scan.Projection source) {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}
    (short : ipc.schema.ipc.batches < file.groups.length) :
    convert limits.snapshot caps ipc file.bytes selection =
      .error (.writer (.batchLimit file.groups.length ipc.schema.ipc.batches)) := by
  rw [convert_eq eligible]
  simp [Arrow.RecursiveSchema.Binary.Stream.Writer.emit, Arrow.RecursiveSchema.Binary.Stream.Writer.serialize,
    short]; rfl

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join
