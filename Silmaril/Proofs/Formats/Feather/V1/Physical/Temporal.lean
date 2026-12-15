module

public import Silmaril.Formats.Feather.V1.Physical.Defs
import Silmaril.Formats.Feather.V1.Physical.Thms
import Silmaril.Formats.Feather.V1.Category.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Physical.Temporal

open Silmaril.Formats.Feather.V1 Silmaril.Formats.Feather.V1.Physical

private theorem offset_eq {input : KBytes} {rows start : Nat} {column : Column} {tagged : Cells}
    (wire : ColumnWire input rows start column tagged) : column.values.offset = start := by
  cases wire with
  | fixed w | «variable» w | category w | temporal _ _ w => exact w.offset

private theorem ordered_layout {input : KBytes} {rows start stop : Nat}
    {columns : List Column} {cells : List Cells}
    (layout : ColumnsWire input rows start columns cells stop) :
    start ≤ stop ∧ cells.length = columns.length ∧
      ∀ i (hi : i < columns.length), let col := columns[i]
        ∃ tagged, cells[i]? = some tagged ∧
          (physical columns cells)[i]? = some ⟨col.name, col.values.type, tagged⟩ ∧
          start ≤ col.values.offset ∧ col.values.offset + Category.extent col tagged.kind ≤ stop ∧
          ColumnWire input rows col.values.offset col tagged := by
  induction layout with
  | nil => simp
  | @cons cursor stop col cols tagged rest head tail ih =>
    obtain ⟨bound, count, atIndex⟩ := ih
    refine ⟨by omega, by simp [count], ?_⟩
    intro i hi
    cases i with
    | zero =>
      have eq := offset_eq head
      simp only [List.getElem_cons_zero, eq]
      exact ⟨tagged, rfl, rfl, Nat.le_refl _, bound, head⟩
    | succ i =>
      obtain ⟨value, loc, seen, lo, high, wire⟩ := atIndex i (by simpa using hi)
      exact ⟨value, loc, seen, Nat.le_trans (Nat.le_add_right ..) lo, high, wire⟩

private theorem timestamp_code {input : KBytes} {framing : LegacyFraming input}
    {table : Table} {kinds : List Category.Kind}
    (metadata : Category.MetadataAt framing table kinds)
    {i code : Nat} {zone : String} (found : kinds[i]? = some (.temporal (.timestamp code zone))) :
    code ≤ 3 := by
  obtain ⟨_, _, _, root⟩ := metadata
  obtain ⟨_, _, count, fields⟩ := root.columns
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨_, _, _, _, _, field⟩ := fields i (by omega) lt
  have union := field.union
  rw [eq] at union
  obtain ⟨_, _, _, _, _, _, stamp⟩ := union
  exact stamp.2.2.1

private theorem temporal_payload {input : KBytes} {rows start : Nat} {column : Column}
    {t : Category.Temporal} {raw : List (Option Fixed.Scalar)}
    (ty : column.values.type = t.valuesType) (w : Fixed.ColumnWire input rows start column raw) :
    let a := column.values
    let width := Plain.intWidth t.valuesType
    raw.length = rows ∧ raw.countP Option.isNone = a.nullCount ∧
      ∀ row < rows,
        let pos := start + Plain.bitmapLength a + width * row
        (a.nullCount ≠ 0 → row / 8 < Plain.bitmapLength a) ∧
        pos + width ≤ start + a.totalBytes ∧
        raw[row]? = some (if Plain.validAt input a start row then
          Fixed.scalarOf t.valuesType (input.read pos width) else none) := by
  have absent (row : Nat) : (Fixed.cellAt input column.values start row).isNone =
      !Plain.validAt input column.values start row := by
    unfold Fixed.cellAt
    rw [ty]
    cases t <;> cases Plain.validAt input column.values start row <;> rfl
  rw [w.cells]
  refine ⟨by simp, ?_, ?_⟩
  · rw [w.nullCount, List.countP_map]
    simp [List.countP_eq_length_filter, Function.comp_def, absent]
  intro row lt
  refine ⟨?_, ?_, ?_⟩
  · intro hasNull
    simp only [Plain.bitmapLength, ite_eq_right hasNull, w.length, Int32.paddedLength]
    omega
  · rw [w.totalBytes]
    simp only [Plain.totalBytesOf, ty, w.length]
    cases t <;> simp only [Category.Temporal.valuesType, Plain.intWidth, Int32.paddedLength] <;> omega
  · simp only [List.getElem?_map, List.getElem?_range, lt, Option.map_some,
      Fixed.cellAt, Fixed.wordAt, ty]
    cases t <;> rfl

theorem readFile_ordered {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List Cells} {observation : List PhysicalColumn}
    (wire : Wire framing table cells observation) :
    readFile framing = .ok observation ∧
      Category.readMetadata framing = .ok (table, observation.map (fun c => c.cells.kind)) ∧
      observation.length = table.columns.length ∧
      ∀ i (hi : i < table.columns.length),
        let col := table.columns[i]
        let a := col.values
        ∃ tagged, cells[i]? = some tagged ∧ observation[i]? = some ⟨col.name, a.type, tagged⟩ ∧
          8 ≤ a.offset ∧ a.offset + Category.extent col tagged.kind ≤ framing.metadataStart ∧
          ∀ t, tagged.kind = .temporal t →
            a.type = t.valuesType ∧ t.written = true ∧
            (∀ code zone, t = .timestamp code zone → code ≤ 3) ∧
            ∃ raw, tagged = .temporal t raw ∧ raw.length = table.numRows ∧
              raw.countP Option.isNone = a.nullCount ∧
              ∀ row < table.numRows,
                let width := Plain.intWidth t.valuesType
                let pos := a.offset + Plain.bitmapLength a + width * row
                (a.nullCount ≠ 0 → row / 8 < Plain.bitmapLength a) ∧
                pos + width ≤ a.offset + a.totalBytes ∧
                raw[row]? = some (if Plain.validAt input a a.offset row then
                  Fixed.scalarOf t.valuesType (input.read pos width) else none) := by
  obtain ⟨_, count, byIndex⟩ := ordered_layout wire.layout
  have kinds : observation.map (fun c => c.cells.kind) = cells.map Cells.kind := by
    rw [wire.observed, physical, List.map_map]
    change (table.columns.zip cells).map (Cells.kind ∘ Prod.snd) = _
    rw [← List.map_map, List.map_snd_zip (by omega)]
  refine ⟨readFile_complete wire, by rw [kinds, Category.readMetadata_complete wire.metadata],
    by simp [wire.observed, physical, count], ?_⟩
  intro i hi
  obtain ⟨tagged, loc, seen, lo, high, w⟩ := byIndex i hi
  rw [← wire.observed] at seen
  refine ⟨tagged, loc, seen, lo, high, ?_⟩
  intro t kind
  have validCode (code : Nat) (zone : String) (eq : t = .timestamp code zone) : code ≤ 3 :=
    timestamp_code wire.metadata (i := i) (zone := zone) (by simp [loc, kind, eq])
  cases w with
  | fixed _ | «variable» _ | category _ => cases kind
  | temporal ty written fixed =>
    cases kind
    exact ⟨ty, written, validCode, _, rfl, temporal_payload ty fixed⟩

end Silmaril.Proofs.Formats.Feather.V1.Physical.Temporal
