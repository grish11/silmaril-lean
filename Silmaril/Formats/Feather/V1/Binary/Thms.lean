module

public import Silmaril.Formats.Feather.V1.Binary.Defs
public import Silmaril.Prelude.Bytes.Equiv.Thms
import Silmaril.Proofs.Formats.Feather.V1.Binary
import Silmaril.Proofs.Formats.Feather.V1.BinaryCongr

public section

namespace Silmaril.Formats.Feather.V1.Binary

open Silmaril Silmaril.Formats.Arrow

/-- A successful column check yields the column relation at the cursor. -/
theorem checkColumn_sound {input : KBytes} {numRows index cursor : Nat} {column : Column}
    {cells : List (Option ByteArray)}
    (checked : checkColumn input numRows index cursor column = .ok cells) :
    ColumnWire input numRows cursor column cells :=
  Proofs.Formats.Feather.V1.Binary.checkColumn_sound checked

/-- The bytes of one variable-width slot are preserved across well-formed,
content-equivalent inputs when the column witness fixes the same bounded offset
reads. -/
theorem bytesAt_congr {input input' : KBytes} (inputWf : input.wf = true)
    (input'Wf : input'.wf = true) (content : input ≈ input')
    {array : PrimitiveArray} {start index : Nat}
    (variableType : variableWidth array.type = true)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (offsets : OffsetsWire input array start) (hindex : index < array.length) :
    bytesAt input array start index = bytesAt input' array start index :=
  Proofs.Formats.Feather.V1.BinaryCongr.bytesAt_congr inputWf input'Wf content
    variableType span total offsets hindex

/-- A variable-width column witness transports across well-formed,
content-equivalent inputs with the same byte-cell witness. -/
theorem ColumnWire.congr_of_equiv {input input' : KBytes} (inputWf : input.wf = true)
    (input'Wf : input'.wf = true) (content : input ≈ input')
    {numRows start : Nat} {column : Column} {cells : List (Option ByteArray)}
    (span : start + column.values.totalBytes ≤ input.len)
    (wire : ColumnWire input numRows start column cells) :
    ColumnWire input' numRows start column cells :=
  Proofs.Formats.Feather.V1.BinaryCongr.columnWire_congr_of_equiv inputWf input'Wf content
    span wire

/-- A successful check yields the physical relation for its columns. -/
theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : readFile framing = .ok observation) :
    ∃ table cells, Wire framing table cells observation :=
  Proofs.Formats.Feather.V1.Binary.readFile_sound read

/-- A witness binds the metadata the checker reads, and its first column
satisfies the column relation. -/
theorem first_column {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option ByteArray))} {observation : List PhysicalColumn}
    {column : Column} {columns : List Column}
    (wire : Wire framing table cells observation) (first : table.columns = column :: columns) :
    readTableMetadata framing = .ok table ∧
      ∃ columnCells, ColumnWire input table.numRows Int32.dataStart column columnCells :=
  Proofs.Formats.Feather.V1.Binary.first_column wire first

/-- The adapter boundary: a `utf8` cell of the nullable PLAIN profile is the
byte cell at the same offsets, decoded with `String.fromUTF8?`. -/
theorem utf8_adapter {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    (type : array.type = .utf8) :
    Plain.cellAt input array start index =
      (cellAt input array start index).bind fun bytes => (String.fromUTF8? bytes).map .utf8 :=
  Proofs.Formats.Feather.V1.Binary.utf8_adapter type

/-- The `utf8` obligations of the nullable PLAIN profile include the offset
and text obligations of this layer. -/
theorem of_utf8 {input : KBytes} {array : PrimitiveArray} {start : Nat}
    (type : array.type = .utf8) (wire : Plain.Utf8Wire input array start) :
    OffsetsWire input array start ∧ TextWire input array start :=
  Proofs.Formats.Feather.V1.Binary.of_utf8 type wire

end Silmaril.Formats.Feather.V1.Binary
