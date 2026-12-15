module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Bind
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Compile
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Thms
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Columns.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open
open RecursiveSchema

variable {limits : Int32ByteArrayGroup.Limits} {file : File limits} {caps : Tree.Physical.Limits}
  {opened : Tree.Physical.Source limits.snapshot file.bytes}

public theorem columnBounds (eligible : Eligible file caps) (opened : Tree.Physical.Source limits.snapshot file.bytes)
    (g : Footer.RowGroup) (mem : g ∈ file.metadata.rowGroups) (i : Fin file.schema.width) :
    Physical.ColumnBounds limits caps opened.snapshot g i.val := by
  obtain ⟨bytes, footer, _, _⟩ := Physical.Batch.snapshot_exact (file := file) opened
  refine ⟨eligible.framing, eligible.values, eligible.suffix, ?_⟩
  intro c span fs atCol extent frames
  rw [footer] at extent
  rw [bytes] at frames
  obtain ⟨plain, cap⟩ := eligible.chunks g mem c (List.mem_of_getElem? atCol)
  exact ⟨plain_no_dictionary plain, cap _ _ extent frames⟩

private theorem admission (eligible : Eligible file caps)
    (flat : opened.schema.schema.fields = Physical.Batch.fields file.schema)
    (n : Nat) (hn : n < file.groups.length) :
    ∃ admitted, Tree.Rows.admit opened.schema caps.rows n = .ok admitted := by
  have hg : n < file.metadata.rowGroups.length := file.ordered.length_eq.symm ▸ hn
  let g := file.metadata.rowGroups[n]
  have mem : g ∈ file.metadata.rowGroups := List.getElem_mem hg
  have width := (Physical.Batch.flat_layout flat).1
  have columns := (group_width file mem).trans width.symm
  have limit : opened.schema.leaves.size ≤ caps.rows.maxColumns := width.symm ▸ eligible.width
  have positive : 0 < file.schema.width := by
    obtain ⟨_, ls, eq, _, _, _, _, pos, _⟩ := file.validated.schema
    have len := congrArg List.length file.leaves
    simp [eq] at len
    omega
  have rows : g.numRows.toNat ≤ caps.rows.chunk.maxRows := by
    obtain ⟨c, span, fs, _, atCol, count, _, extent, frames, _⟩ := (file.ordered.get hg hn).2 ⟨0, positive⟩
    have bounds := (eligible.chunks g mem c (List.mem_of_getElem? atCol)).2 span fs extent frames
    exact count ▸ bounds.rows
  have groupAt : opened.snapshot.groupAt n = some g := by
    rw [(Physical.Batch.snapshot_exact (file := file) opened).2.2.2, List.getElem?_eq_getElem hg]
  unfold Tree.Rows.admit
  split
  · simp_all
  · rename_i actual found
    cases Option.some.inj (groupAt.symm.trans found)
    simp only [Tree.Rows.guard, columns, limit, (file.validated.groups g mem).1, rows, eligible.slots g mem,
      ↓reduceDIte, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

private theorem twoPass {Bound : Nat → Type} {Checked Error : Type} (ordinal : Checked → Nat)
    (bindCol : (n : Nat) → Except Error (Bound n))
    (read : (n : Nat) → Bound n → Except Error {v : Checked // ordinal v = n}) (order : List Nat)
    (binds : ∀ n ∈ order, ∃ v, bindCol n = .ok v) (reads : ∀ n b, ∃ v, read n b = .ok v) :
    ∃ result, Tree.Columns.checked ordinal bindCol read order = .ok result := by
  have first : ∃ bs, Tree.Columns.bindAll bindCol order = .ok bs := by
    induction order with
    | nil => exact ⟨_, rfl⟩
    | cons n tail ih =>
      obtain ⟨_, h⟩ := binds n List.mem_cons_self
      obtain ⟨⟨_, _⟩, t⟩ := ih (fun j mem => binds j (List.mem_cons_of_mem _ mem))
      simp only [Tree.Columns.bindAll, h, t, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
  have second (bs : List (Sigma Bound)) : ∃ xs, Tree.Columns.readAll ordinal read bs = .ok xs := by
    induction bs with
    | nil => exact ⟨_, rfl⟩
    | cons b tail ih =>
      obtain ⟨n, v⟩ := b
      obtain ⟨⟨_, _⟩, h⟩ := reads n v
      obtain ⟨⟨_, _⟩, t⟩ := ih
      simp only [Tree.Columns.readAll, h, t, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
  obtain ⟨⟨bs, _⟩, h⟩ := first
  obtain ⟨⟨_, _⟩, t⟩ := second bs
  simp only [Tree.Columns.checked, h, t, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

private theorem finishPass {α β ε : Type} {pass : Except ε α} {pack : α → β}
    (success : ∃ v, pass = .ok v) : ∃ out, (pass >>= fun v => pure (pack v)) = .ok out := by
  obtain ⟨v, rfl⟩ := success
  exact ⟨_, rfl⟩

public theorem readGroupLeaves_complete (eligible : Eligible file caps)
    (flat : opened.schema.schema.fields = Physical.Batch.fields file.schema) (n : Nat) (hn : n < file.groups.length) :
    ∃ input, Tree.Physical.readGroupLeaves opened.schema caps n = .ok input := by
  have hg : n < file.metadata.rowGroups.length := file.ordered.length_eq.symm ▸ hn
  let g := file.metadata.rowGroups[n]
  have mem : g ∈ file.metadata.rowGroups := List.getElem_mem hg
  obtain ⟨bytes, footer, _, lookup⟩ := Physical.Batch.snapshot_exact (file := file) opened
  have atGroup : file.metadata.rowGroups[n]? = some g := List.getElem?_eq_getElem hg
  obtain ⟨width, matching, _⟩ := Physical.Batch.flat_layout flat
  have wire : Group limits opened.snapshot.bytes opened.snapshot.footer.start file.schema g file.groups[n] := by
    rw [bytes, footer]
    exact file.ordered.get hg hn
  have binds : ∀ j ∈ List.range opened.schema.leaves.size,
      ∃ bound, Tree.Physical.bindLeaf opened.schema n j = .ok bound := by
    intro j hj
    let i : Fin file.schema.width := ⟨j, width ▸ List.mem_range.mp hj⟩
    obtain ⟨bound, read, _⟩ := bindLeaf_complete flat atGroup i
      (fun c atCol => (eligible.chunks g mem c (List.mem_of_getElem? atCol)).1)
    exact ⟨bound, read⟩
  obtain ⟨a, admit⟩ := admission eligible flat n hn
  simp only [Tree.Physical.readGroupLeaves, admit, Except.mapError, bind, Except.bind]
  apply finishPass
  apply twoPass _ _ _ _ binds
  intro j bound
  obtain ⟨hj, _⟩ := Array.getElem?_eq_some_iff.mp bound.selected
  let i : Fin file.schema.width := ⟨j, width ▸ hj⟩
  obtain ⟨_, accepted, _⟩ := Physical.read_column i bound.carrier rfl (matching i _ bound.selected)
    ((lookup n).trans atGroup) wire (columnBounds eligible opened g mem i)
  split
  · simp_all
  · exact ⟨_, rfl⟩

public theorem open_groups (eligible : Eligible file caps) :
    ∃ opened, Tree.Physical.openFile limits.snapshot file.bytes = .ok opened ∧
      opened.schema.schema.fields = Physical.Batch.fields file.schema ∧
      ∀ n < file.groups.length, ∃ input, Tree.Physical.readGroupLeaves opened.schema caps n = .ok input := by
  obtain ⟨source, check, flat⟩ := openFile_complete eligible.schema
  exact ⟨source, check, flat, readGroupLeaves_complete eligible flat⟩

public theorem convert_eq_of_join (eligible : Eligible file caps)
    (join : ∀ source : Tree.Physical.Source limits.snapshot file.bytes,
      Tree.Physical.openFile limits.snapshot file.bytes = .ok source → ∀ n < file.groups.length,
      ∀ input, Tree.Physical.readGroupLeaves source.schema caps n = .ok input →
        ∃ rows, Tree.Rows.joinFor Tree.Physical.Rows.cells (Tree.Physical.Rows.schemaWidths source.schema)
          caps.rows.maxSlots limits.snapshot.maxSchemaDepth source.schema.schema.fields
          input.admission.value.numRows.toNat (Tree.Physical.Rows.tapes input) = .ok rows)
    (selection : (s : Tree.Physical.Rows.Events.Signature) → Scan.Projection s)
    (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    let q := Physical.Batch.request (selection (Physical.Batch.signature file.schema))
    Tree.Physical.Rows.Events.ToIpc.convert limits.snapshot caps ipc file.bytes selection =
      (Arrow.RecursiveSchema.Binary.Stream.Writer.emit ipc (Binary.schema q) (file.groups.map (Binary.batch q))).mapError
        Tree.Physical.Rows.Events.ToIpc.Error.writer := by
  obtain ⟨source, check, flat, groups⟩ := open_groups eligible
  apply Physical.Batch.convert_eq check flat (columnBounds eligible source) _ selection ipc
  intro n hn
  obtain ⟨input, read⟩ := groups n hn
  obtain ⟨⟨rows, exact⟩, joined⟩ := join source check n hn input read
  unfold Tree.Physical.Rows.readGroupChecked
  split
  · simp_all
  · rename_i actual original
    cases Except.ok.inj (read.symm.trans original)
    simp only [joined, Except.mapError, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

public theorem convert_readback (eligible : Eligible file caps)
    {selection : (s : Tree.Physical.Rows.Events.Signature) → Scan.Projection s}
    {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {bytes : KBytes}
    (written : Tree.Physical.Rows.Events.ToIpc.convert limits.snapshot caps ipc file.bytes selection = .ok bytes) :
    let q := Physical.Batch.request (selection (Physical.Batch.signature file.schema))
    Arrow.RecursiveSchema.Binary.Stream.Writer.Readback ipc (Binary.schema q) (file.groups.map (Binary.batch q)) bytes := by
  obtain ⟨source, check, flat⟩ := openFile_complete eligible.schema
  exact Physical.Batch.convert_readback check flat (columnBounds eligible source) written

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open
