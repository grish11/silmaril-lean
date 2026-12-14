module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Single.Defs
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Collect.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms
import Silmaril.Formats.Arrow.Events.Thms
import Silmaril.Semantics.Relational.Table.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Single

open Silmaril.Relational
open Silmaril.Formats
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatProjection.Events

private theorem schema_eq {schema : Scan.Schema String Kind} {i : Fin schema.width}
    {name : String} {nullable : Bool}
    (width : schema.width = 1) (field : schema.kind i = (name, .int32 nullable)) :
    schema = singleInt32Schema name nullable := by
  rcases schema with ⟨n, kind⟩
  change n = 1 at width
  subst n
  have same : kind = fun _ => (name, .int32 nullable) := by
    funext j
    rw [Subsingleton.elim j i]
    exact field
  rw [same]
  rfl

theorem singleInt32_equivalent_iff {schema : Scan.Schema String Kind} {trace : Arrow.Events.Trace schema Cell Error}
    {i : Fin schema.width} {name : String} {nullable : Bool} {slots : List (Option Int32)}
    (width : schema.width = 1) (field : schema.kind i = (name, .int32 nullable)) :
    Arrow.Events.EventStream.Equivalent (.ok ⟨schema, trace⟩)
      (.ok ⟨singleInt32Schema name nullable, singleInt32Trace name nullable slots⟩) ↔
    trace.termination = .eos ∧ ToIpc.collectedColumn? trace.collect.table i.val = some (.int32 slots) := by
  have same := schema_eq width field
  subst schema
  rw [Arrow.Events.EventStream.equivalent_open_iff]
  let project : Scan.Row (singleInt32Schema name nullable) Cell → Option Int32 := fun row => row i
  have injective : Function.Injective project := by
    intro a b h
    funext j
    have eq : j = i := Subsingleton.elim (α := Fin 1) j i
    cases eq
    exact h
  have reference : (singleInt32Trace name nullable slots).rows.map project = slots := by
    simp only [singleInt32Trace, Arrow.Events.Trace.rows, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      AlignedColumns.toRows_ofRows]
    erw [List.map_map]
    exact List.map_id slots
  have lookup : ToIpc.collectedColumn? trace.collect.table i.val = some (.int32 (trace.rows.map project)) := by
    change ToIpc.collectedColumn? ⟨singleInt32Schema name nullable, trace.rows⟩ i.val = _
    simp only [ToIpc.collectedColumn?, dite_eq_left i.isLt]
    rfl
  rw [lookup, Option.some.injEq, Arrow.MixedFlat.Timestamp.Column.int32.injEq]
  constructor
  · rintro ⟨rows, eos⟩
    exact ⟨eos, rows ▸ reference⟩
  · rintro ⟨eos, slotsEq⟩
    exact ⟨(List.map_inj_right injective).mp (slotsEq.trans reference.symm), eos⟩

theorem readAll_single_int32_equivalent {checked : Checked} {limits : Limits} {input : Silmaril.Formats.Bytes}
    {ordinal : Nat} {trace : Trace checked} {position : Fin checked.width}
    {name : String} {layout : FlatColumn.Layout} {binding : FlatColumn.Binding checked.snapshot ⟨name, .int32, layout⟩}
    {expected : Fin checked.snapshot.metadata.rowGroups.length → List (Option Int32)}
    (opened : openFile limits input #[ordinal] = .ok checked)
    (selected : checked.bindings position = .int32 name layout binding)
    (witness : ∀ j : Fin checked.snapshot.metadata.rowGroups.length,
      let group := checked.snapshot.metadata.rowGroups[j.val]
      ∃ chunk span, group.columns[binding.columnOrdinal]? = some chunk ∧
        FlatColumn.Expanded.OrderedInt32.Column limits.primitive.column.column.framing group chunk span
          .uncompressed (expected j) layout binding)
    (read : readAll limits input #[ordinal] = .ok ⟨checked.schema, trace⟩) (eos : trace.termination = .eos) :
    let nullable := layout.repetition == .optional
    Arrow.Events.EventStream.Equivalent (readAll limits input #[ordinal])
      (.ok ⟨singleInt32Schema name nullable, singleInt32Trace name nullable (List.ofFn expected).flatten⟩) := by
  obtain ⟨_, width, _⟩ := openFile_exact opened
  obtain ⟨_, collected⟩ := ToIpc.readAll_collect_int32 opened selected witness read eos
  rw [read] at collected ⊢
  apply (singleInt32_equivalent_iff (i := position) width (by simp [selected, Bound.field])).mpr
  exact ⟨eos, congrArg Prod.snd (Except.ok.inj collected)⟩

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Single
