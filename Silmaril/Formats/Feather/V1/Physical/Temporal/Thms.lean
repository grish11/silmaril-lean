module

public import Silmaril.Formats.Feather.V1.Physical.Defs
import Silmaril.Proofs.Formats.Feather.V1.Physical.Temporal

public section

namespace Silmaril.Formats.Feather.V1.Physical

/-- The mixed reader returns every column in metadata order. For each temporal
member, the stored payload at every row is signed INT64 (timestamp) or INT32
(date32 and time32), masked by the optional LSB-first bitmap. Both accesses
fit before the metadata. No timezone policy or calendar conversion is applied. -/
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
                  Fixed.scalarOf t.valuesType (input.read pos width) else none) :=
  Proofs.Formats.Feather.V1.Physical.Temporal.readFile_ordered wire

end Silmaril.Formats.Feather.V1.Physical
