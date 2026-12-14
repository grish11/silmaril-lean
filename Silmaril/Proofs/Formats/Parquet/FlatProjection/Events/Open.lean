module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Open.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import all Silmaril.Formats.Parquet.FlatProjection.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.Open

open Silmaril.Formats Parquet
open Silmaril.Formats.Parquet.FlatProjection.Events

theorem flat_of_leaves {snapshot : Snapshot.Checked} {names : List String}
    (ls : FlatColumn.Expanded.OrderedInt32.Leaves snapshot names)
    (childless : ∀ i, (ls.binding i).leaf.numChildren.getD 0 = 0) :
    FlatSchema snapshot.metadata.schema := by
  obtain ⟨root, leaves, schema, arity, len⟩ := ls.schema
  have order := ls.schema_order
  rw [schema, List.tail_cons] at order
  refine ⟨root, leaves, schema, by rwa [len], by rw [order]; exact ls.distinct, ?_⟩
  intro leaf mem
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem mem
  let i : Fin names.length := ⟨k, len ▸ lt⟩
  obtain ⟨pos, _, physical, rep⟩ := ls.identity i
  have same : leaves[k] = (ls.binding i).leaf := by simpa [schema, i, lt] using pos
  rw [same, physical, rep]
  refine ⟨rfl, childless i, ?_⟩
  cases ls.layout i <;> simp [FlatColumn.Layout.repetition]

private theorem find_name {leaves : List Footer.SchemaElement} {leaf : Footer.SchemaElement} {i : Nat}
    (distinct : (leaves.map (·.name)).Nodup) (pos : leaves[i]? = some leaf) :
    leaves.findIdx? (fun l => l.name == leaf.name) = some i := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp pos
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨lt, by simp, fun j hj same => ?_⟩
  have eq : j = i := (distinct.getElem_inj (hi := by simp; omega) (hj := by simp; omega)).mp
    (by simpa using same)
  omega

theorem bindColumn_complete {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection}
    (flat : FlatSchema snapshot.metadata.schema) (b : FlatColumn.Binding snapshot selection) :
    FlatColumn.bindColumn snapshot selection = .ok b := by
  obtain ⟨root, leaves, schema, count, distinct, valid⟩ := flat
  have pos : leaves[b.columnOrdinal]? = some b.leaf := by simpa [schema] using b.leafAt
  have found := find_name distinct pos
  rw [b.leafName] at found
  have all : leaves.all (fun leaf => leaf.physicalType.isSome && leaf.numChildren.getD 0 == 0 &&
      (leaf.repetition == some .required || leaf.repetition == some .optional)) := by
    simpa [and_assoc] using valid
  unfold FlatColumn.bindColumn
  simp only [schema, count, all, found, bne_self_eq_false, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i absent
    rw [b.leafAt] at absent
    contradiction
  · rename_i leaf present
    cases Option.some.inj (present.symm.trans b.leafAt)
    simp [b.leafName, b.leafPhysical, b.leafRepetition, pure, Except.pure]

theorem bindOrdinal_int32_complete {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    (flat : FlatSchema snapshot.metadata.schema) (b : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩)
    (limits : Footer.Limits) :
    bindOrdinal limits snapshot b.columnOrdinal = .ok (.int32 name layout b) := by
  have bound := bindColumn_complete flat b
  obtain ⟨ordinal, leaf, pos, named, physical, repetition⟩ := b
  change leaf.name = name at named
  subst name
  cases layout <;>
    simp [bindOrdinal, FlatProjection.bindOrdinal, FlatProjection.bindLeaf, pos, repetition,
      FlatColumn.Layout.repetition, physical, bound, FlatProjection.Bound.ordinal, FlatProjection.Bound.binding,
      bind, Except.bind, Except.mapError, Except.map, pure, Except.pure]

theorem openFile_int32_complete {limits : Limits} {input : Bytes} {ordinals : Array Nat} {checked : Checked}
    (snapshot : Snapshot.check (Failure := Unit) limits.primitive.column.snapshot input = .ok checked.snapshot)
    (flat : FlatSchema checked.snapshot.metadata.schema) (fits : OpenFits limits checked ordinals)
    (selected : ∀ i, ∃ name layout b, checked.bindings i = .int32 name layout b) :
    openFile limits input ordinals = .ok checked := by
  obtain ⟨s, width, bindings⟩ := checked
  obtain ⟨bytes, fields, rows, groups, size, order⟩ := fits
  change width = ordinals.size at size
  subst width
  have file := (Snapshot.check_bytes snapshot) ▸ bytes
  have count := (Snapshot.check_groups snapshot).1.symm ▸ groups
  have bound : sequence (fun i : Fin ordinals.size =>
      bindAt limits.primitive.column.snapshot.footer s i.val ordinals[i]) = .ok bindings := by
    apply sequence_ok_iff.mpr
    intro i
    obtain ⟨name, layout, b, pos⟩ := selected i
    have ordinal := order i
    change bindings i = _ at pos
    change (bindings i).ordinal = ordinals[i] at ordinal
    rw [pos] at ordinal
    change b.columnOrdinal = ordinals[i] at ordinal
    simp only [bindAt, ← ordinal, bindOrdinal_int32_complete flat b, Except.mapError, pos]
  simp only [openFile, snapshot, Nat.not_lt.mpr file, Nat.not_lt.mpr fields, Nat.not_lt.mpr rows,
    Nat.not_lt.mpr count, ↓reduceIte, bind, Except.bind, Except.mapError, bound, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.Open
