module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Defs
import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Mathlib.Data.List.Forall2
import Silmaril.Formats.Arrow.Events.Thms
import Silmaril.Semantics.Relational.Table.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection

open Silmaril.Relational
open Silmaril.Formats
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatProjection.Events

private theorem equivalent_of_columns {checked : Checked} {framing : Page.Limits}
    (p : Int32Projection checked framing) (nonempty : 0 < checked.width)
    {schema : Scan.Schema String Kind} {trace : Arrow.Events.Trace schema Cell Error}
    (fields : schema = p.schema) (eos : trace.termination = .eos)
    (slots : ∀ i : Fin checked.width, ToIpc.collectedColumn? trace.collect.table i.val =
      some (.int32 (List.ofFn (p.slots i)).flatten)) :
    Arrow.Events.EventStream.Equivalent (.ok ⟨schema, trace⟩) (.ok ⟨p.schema, p.trace⟩) := by
  subst schema
  let actual : Scan.Columns p.schema Cell := .ofRows trace.rows
  have values : actual.values = p.batch.values := by
    funext i
    have h := slots i
    change ToIpc.collectedColumn? ⟨p.schema, trace.rows⟩ i.val = _ at h
    simp only [ToIpc.collectedColumn?, dite_eq_left i.isLt] at h
    exact Arrow.MixedFlat.Timestamp.Column.int32.inj (Option.some.inj h)
  have same : actual = p.batch := AlignedColumns.ext
    (by rw [← actual.length_eq ⟨0, nonempty⟩, values, p.batch.length_eq]) values
  rw [Arrow.Events.EventStream.equivalent_open_iff]
  refine ⟨?_, eos⟩
  have reference : p.trace.rows = p.batch.toRows := by
    simp [Int32Projection.trace, Arrow.Events.Trace.rows]
  rw [reference, ← same]
  exact (AlignedColumns.toRows_ofRows trace.rows).symm

theorem readAll_int32_equivalent {checked : Checked} {limits : Limits} {input : Silmaril.Formats.Bytes}
    {ordinals : Array Nat} (opened : openFile limits input ordinals = .ok checked)
    (nonempty : 0 < ordinals.size) (p : Int32Projection checked limits.primitive.column.column.framing)
    (eos : (checked.trace limits).termination = .eos) :
    Arrow.Events.EventStream.Equivalent (readAll limits input ordinals) (.ok ⟨p.schema, p.trace⟩) := by
  obtain ⟨_, width, _⟩ := openFile_exact opened
  have read := readAll_opened opened
  rw [read]
  apply equivalent_of_columns p (width.symm ▸ nonempty) p.schema_eq eos
  intro i
  obtain ⟨_, collected⟩ := ToIpc.readAll_collect_int32 opened (p.selected i) (p.witness i) read eos
  rw [read] at collected
  exact congrArg Prod.snd (Except.ok.inj collected)

theorem readGroup_int32_complete {checked : Checked} {limits : Limits}
    (p : Int32Projection checked limits.primitive.column.column.framing) (nonempty : 0 < checked.width)
    (j : Fin checked.snapshot.metadata.rowGroups.length)
    (atGroup : checked.snapshot.groupAt j.val = some checked.snapshot.metadata.rowGroups[j.val])
    (fits : p.GroupFits limits.primitive.column.column j) :
    checked.readGroup limits j.val = .ok (p.groupBatch j) := by
  -- Identify the binding family so the schema transport in groupBatch reduces.
  obtain ⟨snapshot, width, bindings⟩ := checked
  obtain ⟨name, layout, binding, selected, slots, witness⟩ := p
  revert j name layout slots
  dsimp only
  intro j atGroup name layout binding selected slots witness fits
  have eq := funext selected
  subst bindings
  apply readGroup_columns.mpr
  constructor
  · obtain ⟨_, _, pos, col⟩ := witness ⟨0, nonempty⟩ j
    have rows := (fits _ _ _ pos col.facts.1).rows
    simp [Checked.groupRows, atGroup, Nat.not_lt.mpr rows, Int32Projection.groupBatch, pure, Except.pure]
  · intro i
    obtain ⟨_, _, pos, col⟩ := witness i j
    have read := Int32ByteArrayGroup.V2Plain.readColumnFor_complete (limits := limits.primitive.column)
      atGroup pos col (fits i _ _ pos col.facts.1)
    simp [Bound.read, FlatColumn.readColumn, read, Except.mapError, Int32Projection.groupBatch]

theorem trace_int32_complete {checked : Checked} {limits : Limits} {input : Bytes} {ordinals : Array Nat}
    (opened : openFile limits input ordinals = .ok checked) (nonempty : 0 < ordinals.size)
    (p : Int32Projection checked limits.primitive.column.column.framing)
    (fits : ∀ j, p.GroupFits limits.primitive.column.column j) :
    checked.trace limits = ⟨List.ofFn p.groupBatch, .eos⟩ := by
  obtain ⟨snap, width, _⟩ := openFile_exact opened
  obtain ⟨count, groups⟩ := Snapshot.check_groups snap
  apply trace_of_indexed
  rw [Checked.indices, count, List.forall₂_iff_get]
  refine ⟨by simp, ?_⟩
  intro j hj _
  have lt : j < checked.snapshot.metadata.rowGroups.length := by simpa using hj
  have atGroup := (groups j).trans (List.getElem?_eq_getElem lt)
  simpa using readGroup_int32_complete p (width.symm ▸ nonempty) ⟨j, lt⟩ atGroup (fits ⟨j, lt⟩)

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection
