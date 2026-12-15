module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Wire
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Metadata
import Silmaril.Formats.Parquet.Footer.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.NestedLeaf.Defs

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain

open Silmaril.Formats Parquet Footer Footer.ListNames
open MapFile.V2Plain

variable {l : ListFile.V2Plain.Limits} {r : Root}

public theorem leaves {α : Type} (project : List (Nat × String) → PhysicalType → α)
    (n : Names) {depth : Nat} (fits : 4 ≤ depth) :
    schemaLeavesWith project depth n.schema =
      .ok [project [(1, n.outer), (2, "key_value"), (3, "key")] .int32,
        project [(1, n.outer), (2, "key_value"), (4, "value")] .int32] := by
  rw [schemaLeavesWith_eq]
  have h0 : depth ≠ 0 := by omega
  have h1 : ¬ depth ≤ 1 := by omega
  have h2 : ¬ depth ≤ 2 := by omega
  have h3 : ¬ depth ≤ 3 := by omega
  cases exp : n.explicitRoot <;>
    simp [schemaLeavesWithList, listGo.eq_def, Names.schema, Names.top, Names.parent, wrapper, keyNode, valueNode,
      exp, h0, h1, h2, h3, pure, Except.pure]

private theorem column {path : List String} {start : Nat} {c : ColumnChunk} {s : Span}
    (h : Column start path c s) : validateColumn start c = .ok () := by
  obtain ⟨_, _, _, _, dict, index, oi, ol, ci, cl, bloom, bl⟩ := h.profile
  have span := checkDataSpan_some_iff.mpr h.interval
  have stop : ¬ (s.stop : Int) ≤ c.metadata.dataPageOffset := by have := h.interval; omega
  simp [validateColumn, validateColumn.checkOptionalSpan, Int.not_lt.mpr h.slots, Int.not_lt.mpr h.expanded,
    dict, index, oi, ol, ci, cl, bloom, bl, span, stop, bind, Except.bind, pure, Except.pure]

private theorem ok_bind {α β : Type} (x : α) (f : α → Except ValidationError β) :
    (Except.ok x >>= f) = f x := rfl

private theorem groups_ok (gs : List RowGroup) (n : Int)
    (step : RowGroup → Int → Except ValidationError (ForInStep Int))
    (ok : ∀ g ∈ gs, ∀ k, step g k = .ok (.yield (k + g.numRows))) :
    forIn gs n step = .ok (n + (gs.map (·.numRows)).sum) := by
  induction gs generalizing n with
  | nil => simp [pure, Except.pure]
  | cons g gs ih =>
    rw [List.forIn_cons, ok g (by simp), ok_bind]
    simpa [Int.add_assoc] using ih (n + g.numRows) (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))

private theorem validation (o : Origin l r) :
    Footer.validate o.footer.start l.file.snapshot.maxSchemaDepth o.metadata = .ok () := by
  obtain ⟨_, wire⟩ := o.wire
  have version : ¬ (o.metadata.version ≠ 1 ∧ o.metadata.version ≠ 2) := by have := o.version; omega
  have path : schemaLeaves l.file.snapshot.maxSchemaDepth o.metadata.schema =
      .ok [([o.names.outer, "key_value", "key"], .int32), ([o.names.outer, "key_value", "value"], .int32)] := by
    rw [wire.schema, schemaLeaves, leaves _ _ o.depth]
    rfl
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq, version, ↓reduceIte, path, ok_bind]
  rw [groups_ok]
  · simp [ok_bind, ← o.rows, pure, Except.pure]
  · intro g mem k
    obtain ⟨b, h⟩ := o.groups g mem
    simp [Int.not_lt.mpr h.rows, Int.not_lt.mpr h.size, h.columns, h.key.pathEq, h.value.pathEq,
      h.key.physical, h.value.physical,
      List.forIn_cons, column h.key, column h.value, ok_bind, pure, Except.pure]

public theorem footer_read (o : Origin l r) :
    Footer.readFooter l.file.snapshot.footer o.bytes = .ok (o.footer, o.metadata) := by
  obtain ⟨_, wire⟩ := o.wire
  have parsed := metadata wire
  have len : (fileBytes o.bytes o.footer.start o.footer.stop).length = footerLength o.bytes := by
    have inside := o.framed.stop
    have width := o.framed.width
    simp only [fileBytes, Bytes.length, ByteArray.size_extract] at inside ⊢
    omega
  exact readFooter_ok_iff.mpr ⟨o.framed, _, framed_slice o.framed, by simpa [len] using parsed⟩

public theorem opened (o : Origin l r) (size : o.bytes.length ≤ l.file.maxFileBytes) :
    ∃ snap, openFile l.file o.bytes = .ok (snap, o.names) ∧
      snap.bytes = o.bytes ∧ snap.footer = o.footer ∧ snap.metadata = o.metadata := by
  let snap : Snapshot.Checked := ⟨o.bytes, o.footer, o.metadata, o.metadata.rowGroups.toArray, false, false⟩
  have check : Snapshot.check (Failure := Unit) l.file.snapshot o.bytes = .ok snap := by
    simp [snap, Snapshot.check, footer_read o, validation o, Except.mapError, bind, Except.bind, pure, Except.pure]
  obtain ⟨fs, wire⟩ := o.wire
  let reader := ColumnOrder.footerReader l.file.snapshot.footer snap
  change MetadataWire reader fs o.names o.metadata at wire
  obtain ⟨start, stop, a, b, c, d, e, unique, sch⟩ := wire.items
  let field : ThriftCompact.Traversal.Field := ⟨2, .payload .list, start, stop⟩
  have raw : NestedLeaf.readItems l.file.snapshot.footer snap = .ok (field, [a, b, c, d, e]) := by
    have cap : ¬ snap.footer.stop - snap.footer.start > l.file.snapshot.footer.maxFooterBytes := by
      exact Nat.not_lt.mpr (o.framed.width.symm ▸ o.framed.cap)
    have top := indexed wire.indexed
    have sub := items sch rfl
    simp [NestedLeaf.readItems, cap, ← show reader = ColumnOrder.footerReader _ snap from rfl,
      top, ColumnOrder.field?, unique, sub, field, Except.mapError, bind, Except.bind, pure, Except.pure]
  have shape : namesOf snap.metadata.schema = some o.names := by
    change namesOf o.metadata.schema = _
    rw [wire.schema]
    cases o.names with
    | mk root outer explicit_ =>
      cases explicit_ <;> simp [namesOf, Names.schema, Names.top, Names.parent]
  refine ⟨snap, ?_, rfl, rfl, rfl⟩
  simp [openFile, Nat.not_lt.mpr size, check, shape, raw,
    ← show reader = ColumnOrder.footerReader _ snap from rfl, sch.unmarked,
    annotation sch.map, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain
