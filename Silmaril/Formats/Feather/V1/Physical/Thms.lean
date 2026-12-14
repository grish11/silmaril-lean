module

public import Silmaril.Formats.Feather.V1.Physical.Defs
public import Silmaril.Prelude.Bytes.Equiv.Thms
public import Silmaril.Formats.Feather.V1.Metadata.Thms
import Silmaril.Proofs.Formats.Feather.V1.Physical
import Silmaril.Proofs.Formats.Feather.V1.PhysicalColumnCongr
import Silmaril.Proofs.Formats.Feather.V1.PhysicalCongr
import Silmaril.Formats.Feather.V1.Category.Thms

public section

namespace Silmaril.Formats.Feather.V1.Physical

open Silmaril Silmaril.Formats.Arrow

/-- A successful column walk yields the layout relation, with the cells'
kinds equal to the metadata kinds. -/
theorem checkColumns_sound {input : KBytes} {limit numRows index cursor : Nat}
    {columns : List Column} {kinds : List Category.Kind} {cells : List Cells}
    (checked : checkColumns input limit numRows index cursor columns kinds = .ok cells) :
    ColumnsWire input numRows cursor columns cells limit ∧ cells.map Cells.kind = kinds :=
  Proofs.Formats.Feather.V1.Physical.checkColumns_sound checked

/-- A successful check yields the mixed physical relation for its columns. -/
theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : readFile framing = .ok observation) :
    ∃ table cells, Wire framing table cells observation :=
  Proofs.Formats.Feather.V1.Physical.readFile_sound read

/-- Every mixed physical witness is accepted by `readFile`, with exactly its
physical observation. Together with `readFile_sound`, this gives the reader /
relation correspondence for the supported mixed profile. -/
theorem readFile_complete {input : KBytes} {framing : LegacyFraming input}
    {table : Table} {cells : List Cells} {observation : List PhysicalColumn}
    (wire : Wire framing table cells observation) :
    readFile framing = .ok observation :=
  Proofs.Formats.Feather.V1.Physical.readFile_complete wire

/-- Every fixed-width witness is a mixed witness, with its columns tagged
`fixed` in the same order. -/
theorem of_fixed {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option Fixed.Scalar))} {observation : List Fixed.PhysicalColumn}
    (wire : Fixed.Wire framing table cells observation) :
    Wire framing table (cells.map .fixed) (observation.map PhysicalColumn.ofFixed) :=
  Proofs.Formats.Feather.V1.Physical.of_fixed wire

/-- Every variable-width witness is a mixed witness, with its columns tagged
`variable` in the same order. -/
theorem of_binary {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option ByteArray))} {observation : List Binary.PhysicalColumn}
    (wire : Binary.Wire framing table cells observation) :
    Wire framing table (cells.map .variable) (observation.map PhysicalColumn.ofBinary) :=
  Proofs.Formats.Feather.V1.Physical.of_binary wire

/-- Every witness of the CATEGORY profile is a mixed witness for the same
metadata and kinds, in the same order. Its PLAIN `int32` and `utf8` columns
become fixed-width and variable-width columns, and its CATEGORY columns keep
their indices and levels instead of the projected labels. -/
theorem of_category {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Category.Kind} {labels : List (List (Option Value))}
    {observation : Feather.V2.FlatTable}
    (wire : Category.Wire framing table kinds labels observation) :
    ∃ cells, cells.map Cells.kind = kinds ∧
      Wire framing table cells (physical table.columns cells) :=
  Proofs.Formats.Feather.V1.Physical.of_category wire

/-- A mixed fixed-width physical-column witness transports across well-formed
content-equivalent `KBytes`, keeping the same tagged scalar cells exactly.
This theorem is only for the `fixed` constructor; it does not cover variable
or CATEGORY columns, and it does not lift to `ColumnsWire` or whole-file
`Wire`. -/
theorem ColumnWire.fixed_congr_of_equiv {input input' : KBytes}
    (inputWf : input.wf = true) (input'Wf : input'.wf = true)
    (content : input ≈ input') {numRows start : Nat} {column : Column}
    {cells : List (Option Fixed.Scalar)}
    (range : start + column.values.totalBytes ≤ input.len)
    (wire : ColumnWire input numRows start column (.fixed cells)) :
    ColumnWire input' numRows start column (.fixed cells) :=
  Proofs.Formats.Feather.V1.PhysicalColumnCongr.columnWire_fixed_congr_of_equiv
    inputWf input'Wf content range wire

/-- A mixed `UTF8` variable-width physical-column witness transports across
well-formed content-equivalent `KBytes`, keeping the same tagged byte cells
exactly. This theorem is only for the `variable` constructor at stored type
`UTF8`; it does not cover CATEGORY, list lifts or whole-file transport. -/
theorem ColumnWire.utf8_congr_of_equiv {input input' : KBytes}
    (inputWf : input.wf = true) (input'Wf : input'.wf = true)
    (content : input ≈ input') {numRows start : Nat} {column : Column}
    {cells : List (Option ByteArray)}
    (type : column.values.type = .utf8)
    (range : start + column.values.totalBytes ≤ input.len)
    (wire : ColumnWire input numRows start column (.variable cells)) :
    ColumnWire input' numRows start column (.variable cells) :=
  Proofs.Formats.Feather.V1.PhysicalColumnCongr.columnWire_utf8_congr_of_equiv
    inputWf input'Wf content type range wire

/-- A mixed categorical physical-column witness transports across well-formed
content-equivalent `KBytes`, keeping the same category metadata, fixed index
cells and level byte cells exactly. This theorem is only for the `category`
constructor; it does not lift to `ColumnsWire` or whole-file `Wire`. -/
theorem ColumnWire.category_congr_of_equiv {input input' : KBytes}
    (inputWf : input.wf = true) (input'Wf : input'.wf = true)
    (content : input ≈ input') {numRows start : Nat} {column : Column}
    {metadata : Category.Levels} {indices : List (Option Fixed.Scalar)}
    {levels : List (Option ByteArray)}
    (range : start + Category.extent column (.category metadata) ≤ input.len)
    (wire : ColumnWire input numRows start column (.category metadata indices levels)) :
    ColumnWire input' numRows start column (.category metadata indices levels) :=
  Proofs.Formats.Feather.V1.PhysicalColumnCongr.columnWire_category_congr_of_equiv
    inputWf input'Wf content range wire

/-- A mixed temporal physical-column witness transports across well-formed
content-equivalent `KBytes`, keeping the same temporal metadata and raw stored
scalar cells exactly. This theorem is only for the `temporal` constructor; it
is not a general `ColumnWire` transport theorem. -/
theorem ColumnWire.temporal_congr_of_equiv {input input' : KBytes}
    (inputWf : input.wf = true) (input'Wf : input'.wf = true)
    (content : input ≈ input') {numRows start : Nat} {column : Column}
    {metadata : Category.Temporal} {cells : List (Option Fixed.Scalar)}
    (range : start + Category.extent column (.temporal metadata) ≤ input.len)
    (wire : ColumnWire input numRows start column (.temporal metadata cells)) :
    ColumnWire input' numRows start column (.temporal metadata cells) :=
  Proofs.Formats.Feather.V1.PhysicalColumnCongr.columnWire_temporal_congr_of_equiv
    inputWf input'Wf content range wire

/-- A mixed physical-column witness transports across well-formed,
content-equivalent `KBytes`, keeping exactly the same tagged cells. This covers
all current constructors: fixed-width, variable-width, CATEGORY and temporal.
It does not yet lift to the whole-file `Wire`. -/
theorem ColumnWire.congr_of_equiv {input input' : KBytes}
    (inputWf : input.wf = true) (input'Wf : input'.wf = true)
    (content : input ≈ input') {numRows start : Nat} {column : Column}
    {cells : Cells}
    (range : start + Category.extent column cells.kind ≤ input.len)
    (wire : ColumnWire input numRows start column cells) :
    ColumnWire input' numRows start column cells :=
  Proofs.Formats.Feather.V1.PhysicalColumnCongr.columnWire_congr_of_equiv
    inputWf input'Wf content range wire

/-- A mixed physical layout witness transports across well-formed,
content-equivalent `KBytes`, preserving the same per-column witnesses in the
same order. This is the column-list lift only; it does not yet transport the
whole-file `Wire`. -/
theorem ColumnsWire.congr_of_equiv {input input' : KBytes}
    (inputWf : input.wf = true) (input'Wf : input'.wf = true)
    (content : input ≈ input') {numRows cursor stop : Nat}
    {columns : List Column} {cells : List Cells}
    (range : stop ≤ input.len)
    (wire : ColumnsWire input numRows cursor columns cells stop) :
    ColumnsWire input' numRows cursor columns cells stop :=
  Proofs.Formats.Feather.V1.PhysicalColumnCongr.columnsWire_congr_of_equiv
    inputWf input'Wf content range wire

/-- A mixed physical whole-file witness transports across well-formed,
content-equivalent `KBytes` by re-framing the target input at the same metadata
window, preserving the same table, tagged cells and physical observation. -/
theorem Wire.congr_of_equiv {input input' : KBytes}
    (inputWf : input.wf = true) (input'Wf : input'.wf = true)
    (content : input ≈ input') {framing : LegacyFraming input} {table : Table}
    {cells : List Cells} {observation : List PhysicalColumn}
    (wire : Wire framing table cells observation) :
    Wire (Metadata.LegacyFraming.congr_of_equiv inputWf input'Wf content framing)
      table cells observation :=
  Proofs.Formats.Feather.V1.PhysicalCongr.wire_congr_of_equiv
    inputWf input'Wf content wire

/-- For a fixed framing, the mixed physical relation is functional: the bytes
determine the table, the tagged cells and the physical columns. -/
theorem Wire.unique {input : KBytes} {framing : LegacyFraming input} {table table' : Table}
    {cells cells' : List Cells} {observation observation' : List PhysicalColumn}
    (wire : Wire framing table cells observation)
    (wire' : Wire framing table' cells' observation') :
    table = table' ∧ cells = cells' ∧ observation = observation' :=
  Proofs.Formats.Feather.V1.Physical.wire_unique wire wire'

/-- The input bytes alone determine the table, the tagged cells and the
physical columns: the two witnesses may use different framings of the same
input. -/
theorem Wire.unique_input {input : KBytes} {framing framing' : LegacyFraming input}
    {table table' : Table} {cells cells' : List Cells}
    {observation observation' : List PhysicalColumn}
    (wire : Wire framing table cells observation)
    (wire' : Wire framing' table' cells' observation') :
    table = table' ∧ cells = cells' ∧ observation = observation' := by
  obtain ⟨tables, kinds⟩ := Category.MetadataAt.unique_input wire.metadata wire'.metadata
  subst tables
  have same := Proofs.Formats.Feather.V1.Physical.columnsWire_unique wire.layout wire'.layout
    kinds
  subst same
  exact ⟨rfl, rfl, wire.observed.trans wire'.observed.symm⟩

/-- The four-byte header padding read is transported by content-equivalent, well-formed
KBytes trees. This is the byte-level step needed before transporting a mixed physical wire. -/
theorem headerPadding_congr_of_equiv {input input' : KBytes}
    {framing : LegacyFraming input} {framing' : LegacyFraming input'}
    (content : input ≈ input') :
    input.read 4 4 = input'.read 4 4 :=
  Proofs.Formats.Feather.V1.Physical.headerPadding_congr_of_equiv
    (framing := framing) (framing' := framing') content

end Silmaril.Formats.Feather.V1.Physical
