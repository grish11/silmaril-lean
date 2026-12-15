module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Columns
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Cursor
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join
open RecursiveSchema
open Tree.Occurrences (Tape)
open Tree.Physical.Rows (Payload tapes tape)

variable {limits : Int32ByteArrayGroup.Limits} {s : Scan.Schema String WholeFile.Kind}
  {sl : Snapshot.Limits} {snapshot : Snapshot.Checked} {compiled : Tree.Physical.Compiled sl snapshot}
  {caps : Tree.Physical.Limits} {group : Nat} {g : Footer.RowGroup} {cols : Scan.Columns s WholeFile.Value}

public theorem group_join (input : Tree.Physical.GroupLeaves compiled caps group)
    (flat : compiled.schema.fields = Physical.Batch.fields s)
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, Physical.ColumnBounds limits caps snapshot g i.val)
    (nonempty : 0 < s.width) (depth : 0 < sl.maxSchemaDepth) :
    ∃ out, Tree.Rows.joinFor Tree.Physical.Rows.cells (Tree.Physical.Rows.schemaWidths compiled)
      caps.rows.maxSlots sl.maxSchemaDepth compiled.schema.fields input.admission.value.numRows.toNat
      (tapes input) = .ok out ∧ out.val.length = cols.rowCount ∧
      ∀ i : Fin s.width, out.val.map (·[i.val]?) =
        (cols.values i).map (fun x => some (x.map (Tree.Physical.Rows.Value.leaf ∘ Physical.payload (s.kind i).2))) := by
  obtain ⟨aligned, decoded, declared⟩ := aligned_tapes input flat groupAt wire bounds
  have groupEq := Option.some.inj (input.admission.original.symm.trans groupAt)
  have count : input.admission.value.numRows.toNat = cols.rowCount := by rw [groupEq, wire.1]
  have cap : Tree.Rows.slotCount (tapes input) ≤ caps.rows.maxSlots := by
    rw [decoded, declared, ← groupEq]
    exact input.admission.slotLimit
  have single := (Physical.Batch.flat_layout flat).2.2
  have hasLeaves : List.ofFn (Physical.Batch.primitive s) ≠ [] := by
    intro empty
    have := congrArg List.length empty
    simp at this
    omega
  rw [flat, count]
  obtain ⟨out, accepted⟩ := flat_join hasLeaves single depth aligned cap
  refine ⟨out, accepted, out.property.count, ?_⟩
  intro i
  obtain ⟨t, atTape, _, atoms⟩ := tape_column input flat groupAt wire bounds i
  have size : (tapes input).size = (List.ofFn (Physical.Batch.primitive s)).length := by
    simpa using aligned.length_eq.symm
  have trace := out.property.exact
  rw [size] at trace
  have atCol : ((tapes input).map Tape.atoms)[i.val]? = some t.atoms := by simp [atTape]
  rw [Physical.Batch.trace_column single trace (by simp) atCol, atoms, List.map_map]
  exact List.map_congr_left fun x _ => by cases x <;> rfl

variable {file : File limits} {opened : Tree.Physical.Source limits.snapshot file.bytes}

public theorem readGroupChecked_complete (eligible : Physical.Open.Eligible file caps)
    (flat : opened.schema.schema.fields = Physical.Batch.fields file.schema) (n : Nat) (hn : n < file.groups.length) :
    ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema caps n = .ok result ∧
      result.observation.rowCount = file.groups[n].rowCount ∧
      ∀ i : Fin file.schema.width, result.observation.rows.map (·[i.val]?) =
        (file.groups[n].values i).map
          (fun x => some (x.map (Tree.Physical.Rows.Value.leaf ∘ Physical.payload (file.schema.kind i).2))) := by
  obtain ⟨input, read⟩ := Physical.Open.readGroupLeaves_complete eligible flat n hn
  have hg : n < file.metadata.rowGroups.length := file.ordered.length_eq.symm ▸ hn
  let g := file.metadata.rowGroups[n]
  obtain ⟨bytes, footer, _, lookup⟩ := Physical.Batch.snapshot_exact (file := file) opened
  have groupAt : opened.snapshot.groupAt n = some g := (lookup n).trans (List.getElem?_eq_getElem hg)
  have wire : Group limits opened.snapshot.bytes opened.snapshot.footer.start file.schema g file.groups[n] := by
    rw [bytes, footer]
    exact file.ordered.get hg hn
  have nonempty : 0 < file.schema.width := by
    obtain ⟨_, ls, eq, _, _, _, _, pos, _⟩ := file.validated.schema
    have len := congrArg List.length file.leaves
    simp [eq] at len
    omega
  have depth := file.validated.depthFits
  obtain ⟨⟨rows, proof⟩, join, count, indexed⟩ :=
    group_join input flat groupAt wire (Physical.Open.columnBounds eligible opened g (List.getElem_mem hg))
      nonempty (by omega)
  unfold Tree.Physical.Rows.readGroupChecked
  split
  · simp_all
  · rename_i actual original
    cases Except.ok.inj (read.symm.trans original)
    simp only [join, Except.mapError, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, proof.count.symm.trans count, indexed⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join
