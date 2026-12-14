module

public import Silmaril.Formats.Feather.V1.Physical.Defs
import Silmaril.Formats.Feather.V1.Fixed.Thms
import Silmaril.Formats.Feather.V1.Binary.Thms
import Silmaril.Formats.Feather.V1.Category.Thms
import Silmaril.Formats.Feather.V1.Metadata.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Physical

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Physical

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem mapOk {ε α β : Type} (f : α → β) (a : α) :
    f <$> (Except.ok a : Except ε α) = .ok (f a) := by
  rfl

theorem mapErrorOk {ε ε' α : Type} (f : ε → ε') (a : α) :
    Except.mapError f (Except.ok a : Except ε α) = .ok a := by
  rfl

theorem ensure_ok {condition : Prop} [Decidable condition] {error : ProfileError} {u : Unit} :
    Physical.ensure condition error = .ok u ↔ condition := by
  unfold Physical.ensure; split <;> simp_all

theorem checkPlainColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : Cells}
    (checked : Physical.checkPlainColumn input numRows index cursor column = .ok cells) :
    Physical.ColumnWire input numRows cursor column cells ∧ cells.kind = .plain := by
  unfold Physical.checkPlainColumn at checked
  split at checked
  · split at checked
    · rename_i fixedCells read
      cases checked
      exact ⟨.fixed (Fixed.checkColumn_sound read), rfl⟩
    · cases checked
  · split at checked
    · split at checked
      · rename_i byteCells read
        cases checked
        exact ⟨.variable (Binary.checkColumn_sound read), rfl⟩
      · cases checked
    · cases checked

theorem checkColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {kind : Category.Kind} {cells : Cells}
    (checked : Physical.checkColumn input numRows index cursor column kind = .ok cells) :
    Physical.ColumnWire input numRows cursor column cells ∧ cells.kind = kind := by
  cases kind with
  | plain => exact checkPlainColumn_sound checked
  | category metadata =>
    simp only [Physical.checkColumn] at checked
    split at checked
    · rename_i labels read
      cases checked
      exact ⟨.category (Category.checkCategoryColumn_sound read), rfl⟩
    · cases checked
  | temporal metadata =>
    simp only [Physical.checkColumn] at checked
    split at checked
    · rename_i written
      split at checked
      · rename_i fixedCells read
        cases checked
        exact ⟨.temporal written.1 written.2 (Fixed.checkColumn_sound read), rfl⟩
      · cases checked
    · cases checked

theorem checkColumns_sound {input : KBytes} {limit numRows : Nat} :
    ∀ {index cursor : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {kinds : List Category.Kind} {cells : List Cells},
      Physical.checkColumns input limit numRows index cursor columns kinds = .ok cells →
      Physical.ColumnsWire input numRows cursor columns cells limit ∧
        cells.map Cells.kind = kinds := by
  intro index cursor columns
  induction columns generalizing index cursor with
  | nil =>
    intro kinds cells checked
    cases kinds with
    | nil =>
      simp only [Physical.checkColumns] at checked
      split at checked
      · cases checked; subst_vars; exact ⟨.nil _, rfl⟩
      · contradiction
    | cons kind kinds => simp [Physical.checkColumns] at checked
  | cons column columns ih =>
    intro kinds cells checked
    cases kinds with
    | nil => simp [Physical.checkColumns] at checked
    | cons kind kinds =>
      simp only [Physical.checkColumns, bindOk, pure, Except.pure, Except.ok.injEq] at checked
      obtain ⟨first, hFirst, rest, hRest, rfl⟩ := checked
      obtain ⟨wire, hKind⟩ := checkColumn_sound hFirst
      obtain ⟨restWire, hKinds⟩ := ih hRest
      refine ⟨.cons wire ?_, by simp [hKind, hKinds]⟩
      rw [hKind]; exact restWire

theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : Physical.readFile framing = .ok observation) :
    ∃ table cells, Physical.Wire framing table cells observation := by
  simp only [Physical.readFile, bindOk, ensure_ok, exists_const, pure, Except.pure,
    Except.ok.injEq] at read
  obtain ⟨⟨table, kinds⟩, hMeta, header, cells, hCells, rfl⟩ := read
  have hRead : Category.readMetadata framing = .ok (table, kinds) := by
    cases h : Category.readMetadata framing <;> simp_all [Except.mapError]
  obtain ⟨layout, hKinds⟩ := checkColumns_sound hCells
  refine ⟨table, cells, ?_, header, layout, rfl⟩
  rw [hKinds]
  exact Category.readMetadata_sound hRead

private theorem fixed_checkColumn_complete {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option Fixed.Scalar)}
    (wire : Fixed.ColumnWire input numRows cursor column cells) :
    Fixed.checkColumn input numRows index cursor column = .ok cells := by
  simp [Fixed.checkColumn, Fixed.ensure, mapOk, wire.fixed, wire.encoding, wire.length,
    wire.offset, wire.aligned, wire.totalBytes, wire.nullCount, wire.cells]

private theorem plain_checkUtf8_complete {input : KBytes} {array : PrimitiveArray}
    {start index : Nat} (wire : Plain.Utf8Wire input array start) :
    Plain.checkUtf8 input array start index = .ok () := by
  have hFirst : Plain.offsetAt input array start 0 = 0 := wire.first
  have hSigned :
      ((List.range (array.length + 1)).all fun i => Plain.offsetAt input array start i < 2 ^ 31) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hi' : i < array.length + 1 := by simpa [List.mem_range] using hi
    simpa using decide_eq_true (wire.signed i (by omega))
  have hMonotone :
      ((List.range array.length).all fun i =>
        Plain.offsetAt input array start i ≤ Plain.offsetAt input array start (i + 1)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hi' : i < array.length := by simpa [List.mem_range] using hi
    simpa using decide_eq_true (wire.monotone i hi')
  have hText :
      ((List.range array.length).all fun i =>
        !Plain.validAt input array start i || (Plain.utf8Text input array start i).isSome) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hi' : i < array.length := by simpa [List.mem_range] using hi
    cases valid : Plain.validAt input array start i <;> simp
    exact wire.text i hi' valid
  simp [Plain.checkUtf8, Plain.ensure, bindOk, hFirst, hSigned, hMonotone, hText]

private theorem binary_checkOffsets_complete {input : KBytes} {array : PrimitiveArray}
    {start index : Nat} (wire : Binary.OffsetsWire input array start) :
    Binary.checkOffsets input array start index = .ok () := by
  have hSigned :
      ((List.range (array.length + 1)).all fun i =>
        Binary.offsetAt input array start i < 2 ^ (8 * Binary.offsetWidth array.type - 1)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hi' : i < array.length + 1 := by simpa [List.mem_range] using hi
    simpa using decide_eq_true (wire.signed i (by omega))
  have hOffsets :
      (Binary.offsetAt input array start 0 = 0 ∧
        ((List.range array.length).all fun i =>
          Binary.offsetAt input array start i ≤ Binary.offsetAt input array start (i + 1)) = true) := by
    refine ⟨wire.first, ?_⟩
    apply List.all_eq_true.mpr
    intro i hi
    have hi' : i < array.length := by simpa [List.mem_range] using hi
    simpa using decide_eq_true (wire.monotone i hi')
  simp [Binary.checkOffsets, Binary.ensure, bindOk, hSigned, hOffsets]

private theorem binary_checkText_complete {input : KBytes} {array : PrimitiveArray}
    {start index : Nat} (wire : Binary.TextWire input array start) :
    Binary.checkText input array start index = .ok () := by
  by_cases textual : Binary.textual array.type = true
  · have hall :
        ((List.range array.length).all fun i =>
          !Plain.validAt input array start i ||
            (String.fromUTF8? (Binary.bytesAt input array start i)).isSome) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      have hi' : i < array.length := by simpa [List.mem_range] using hi
      cases valid : Plain.validAt input array start i <;> simp
      exact wire textual i hi' valid
    simp [Binary.checkText, Binary.ensure, textual, hall]
  · simp [Binary.checkText, Binary.ensure, textual]

private theorem binary_checkColumn_complete {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option ByteArray)}
    (wire : Binary.ColumnWire input numRows cursor column cells) :
    Binary.checkColumn input numRows index cursor column = .ok cells := by
  have offsets : Binary.checkOffsets input column.values cursor index = .ok () :=
    binary_checkOffsets_complete (index := index) wire.offsets
  have text : Binary.checkText input column.values cursor index = .ok () :=
    binary_checkText_complete (index := index) wire.text
  simp [Binary.checkColumn, Binary.ensure, bindOk, mapOk, offsets, text,
    wire.variableType, wire.encoding, wire.length, wire.offset, wire.aligned,
    wire.totalBytes, wire.nullCount, wire.cells]

private theorem category_checkCategoryColumn_complete {input : KBytes}
    {numRows index cursor : Nat} {column : Silmaril.Formats.Feather.V1.Column}
    {metadata : Category.Levels} {cells : List (Option Value)}
    (wire : Category.CategoryColumnWire input numRows cursor column metadata cells) :
    Category.checkCategoryColumn input numRows index cursor column metadata = .ok cells := by
  have hIndex :
      Category.indexType column.values.type = true ∧ column.values.encoding = .plain ∧
        column.values.length = numRows ∧ column.values.offset = cursor ∧ cursor % 8 = 0 ∧
        column.values.totalBytes = Plain.totalBytesOf input column.values cursor ∧
        column.values.nullCount =
          ((List.range numRows).filter fun i => !Plain.validAt input column.values cursor i).length :=
    ⟨wire.indexType, wire.encoding, wire.length, wire.offset, wire.aligned, wire.totalBytes,
      wire.nullCount⟩
  have hBounds :
      ((List.range numRows).all fun i => !Plain.validAt input column.values cursor i ||
        (decide (Category.indexAt input column.values cursor i <
            2 ^ (8 * Category.indexWidth column.values - 1)) &&
          decide (Category.indexAt input column.values cursor i < metadata.levels.length))) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hi' : i < numRows := by simpa [List.mem_range] using hi
    cases valid : Plain.validAt input column.values cursor i <;> simp [Bool.and_eq_true, decide_eq_true_eq]
    simpa [Bool.and_eq_true, decide_eq_true_eq] using wire.indices i hi' valid
  have hLevels :
      metadata.levels.type = .utf8 ∧ metadata.levels.encoding = .plain ∧
        metadata.levels.nullCount = 0 ∧
        metadata.levels.offset = Category.levelsStart column.values cursor ∧
        metadata.levels.totalBytes =
          Plain.totalBytesOf input metadata.levels (Category.levelsStart column.values cursor) :=
    ⟨wire.levelsType, wire.levelsEncoding, wire.levelsNullFree, wire.levelsOffset, wire.levelsTotal⟩
  have utf8 :
      Plain.checkUtf8 input metadata.levels (Category.levelsStart column.values cursor) index = .ok () :=
    plain_checkUtf8_complete (index := index) wire.levelsUtf8
  simp [Category.checkCategoryColumn, Category.ensure, bindOk, mapOk, mapErrorOk, hIndex,
    hBounds, hLevels, utf8, wire.cells]

private theorem fixedWidth_false_of_variable {type : ValueType}
    (hvariable : Binary.variableWidth type = true) :
    Fixed.fixedWidth type = false := by
  cases type <;> simp [Binary.variableWidth, Binary.offsetWidth, Fixed.fixedWidth] at hvariable ⊢

private theorem checkColumn_complete {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : Cells}
    (wire : Physical.ColumnWire input numRows cursor column cells) :
    Physical.checkColumn input numRows index cursor column cells.kind = .ok cells := by
  cases wire with
  | fixed fixedWire =>
      have checked := fixed_checkColumn_complete (index := index) fixedWire
      simp [Cells.kind, Physical.checkColumn, Physical.checkPlainColumn, fixedWire.fixed, checked]
  | «variable» binaryWire =>
      have notFixed : Fixed.fixedWidth column.values.type = false :=
        fixedWidth_false_of_variable binaryWire.variableType
      have checked := binary_checkColumn_complete (index := index) binaryWire
      simp [Cells.kind, Physical.checkColumn, Physical.checkPlainColumn, notFixed,
        binaryWire.variableType, checked]
  | category categoryWire =>
      have checked := category_checkCategoryColumn_complete (index := index) categoryWire
      simp [Cells.kind, Physical.checkColumn, checked]
  | temporal type written fixedWire =>
      have checked := fixed_checkColumn_complete (index := index) fixedWire
      simp [Cells.kind, Physical.checkColumn, type, written, checked]

private theorem checkColumns_complete {input : KBytes} {numRows : Nat}
    {cursor stop index : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
    {cells : List Cells} (wire : Physical.ColumnsWire input numRows cursor columns cells stop) :
    Physical.checkColumns input stop numRows index cursor columns (cells.map Cells.kind) =
      .ok cells := by
  induction wire generalizing index with
  | nil cursor =>
      simp [Physical.checkColumns]
  | @cons cursor stop column columns cells rest head tail ih =>
      have checkedHead := checkColumn_complete (index := index) head
      have checkedTail := ih (index := index + 1)
      simp [Physical.checkColumns, bindOk, mapOk, checkedHead, checkedTail]

/-- Every mixed physical witness is accepted by `readFile`, with exactly its
physical observation. Together with `readFile_sound`, this gives the reader /
relation correspondence for the supported mixed profile. -/
theorem readFile_complete {input : KBytes} {framing : LegacyFraming input}
    {table : Table} {cells : List Cells} {observation : List PhysicalColumn}
    (wire : Physical.Wire framing table cells observation) :
    Physical.readFile framing = .ok observation := by
  have metadata := Category.readMetadata_complete wire.metadata
  have cellsOk := checkColumns_complete (index := 0) wire.layout
  simp [Physical.readFile, Physical.ensure, bindOk, mapOk, mapErrorOk, metadata,
    wire.headerPadding, cellsOk, wire.observed]

theorem columns_of_fixed {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option Fixed.Scalar))},
      Fixed.ColumnsWire input numRows cursor columns cells stop →
      Physical.ColumnsWire input numRows cursor columns (cells.map .fixed) stop ∧
        (cells.map Cells.fixed).map Cells.kind = columns.map fun _ => .plain
  | _, _, _, _, .nil cursor => ⟨.nil cursor, rfl⟩
  | _, _, _, _, .cons first rest =>
    have ⟨wire, kinds⟩ := columns_of_fixed rest
    ⟨.cons (.fixed first) wire, by simpa [Cells.kind] using kinds⟩

theorem columns_of_binary {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option ByteArray))},
      Binary.ColumnsWire input numRows cursor columns cells stop →
      Physical.ColumnsWire input numRows cursor columns (cells.map .variable) stop ∧
        (cells.map Cells.variable).map Cells.kind = columns.map fun _ => .plain
  | _, _, _, _, .nil cursor => ⟨.nil cursor, rfl⟩
  | _, _, _, _, .cons first rest =>
    have ⟨wire, kinds⟩ := columns_of_binary rest
    ⟨.cons (.variable first) wire, by simpa [Cells.kind] using kinds⟩

theorem of_fixed {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option Fixed.Scalar))} {observation : List Fixed.PhysicalColumn}
    (wire : Fixed.Wire framing table cells observation) :
    Physical.Wire framing table (cells.map .fixed) (observation.map PhysicalColumn.ofFixed) := by
  obtain ⟨layout, kinds⟩ := columns_of_fixed wire.layout
  refine ⟨?_, wire.headerPadding, layout, ?_⟩
  · rw [kinds]; exact Category.metadata_of_plain wire.metadata
  · rw [wire.observed]
    simp [Fixed.physical, Physical.physical, List.zip_map_right, PhysicalColumn.ofFixed]

theorem of_binary {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option ByteArray))} {observation : List Binary.PhysicalColumn}
    (wire : Binary.Wire framing table cells observation) :
    Physical.Wire framing table (cells.map .variable)
      (observation.map PhysicalColumn.ofBinary) := by
  obtain ⟨layout, kinds⟩ := columns_of_binary wire.layout
  refine ⟨?_, wire.headerPadding, layout, ?_⟩
  · rw [kinds]; exact Category.metadata_of_plain wire.metadata
  · rw [wire.observed]
    simp [Binary.physical, Physical.physical, List.zip_map_right, PhysicalColumn.ofBinary]

/-- A PLAIN `int32` or `utf8` column of the CATEGORY profile is a fixed-width
or variable-width physical column. -/
theorem column_of_plain {input : KBytes} {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {labels : List (Option Value)}
    (wire : Plain.ColumnWire input numRows start column labels) :
    ∃ cells, Physical.ColumnWire input numRows start column cells ∧ cells.kind = .plain := by
  have admitted := wire.admittedType
  cases type : column.values.type <;> simp [Plain.admitted, type] at admitted
  · exact ⟨_, .fixed ⟨by simp [Fixed.fixedWidth, type], wire.encoding, wire.length, wire.offset,
      wire.aligned, wire.totalBytes, wire.nullCount, rfl⟩, rfl⟩
  · obtain ⟨offsets, text⟩ := Binary.of_utf8 type (wire.utf8 type)
    exact ⟨_, .variable ⟨by simp [Binary.variableWidth, Binary.offsetWidth, type],
      wire.encoding, wire.length, wire.offset, wire.aligned, wire.totalBytes, offsets, text,
      wire.nullCount, rfl⟩, rfl⟩

theorem columns_of_category {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {kinds : List Category.Kind} {labels : List (List (Option Value))},
      Category.ColumnsWire input numRows cursor columns kinds labels stop →
      ∃ cells, Physical.ColumnsWire input numRows cursor columns cells stop ∧
        cells.map Cells.kind = kinds
  | _, _, _, _, _, .nil cursor => ⟨[], .nil cursor, rfl⟩
  | _, _, _, _, _, .cons (column := column) (kind := kind) first rest => by
    obtain ⟨cells, wire, kinds⟩ := columns_of_category rest
    obtain ⟨head, headWire, headKind⟩ : ∃ head,
        Physical.ColumnWire input numRows _ column head ∧ head.kind = kind := by
      cases kind with
      | plain => exact column_of_plain first
      | category metadata => exact ⟨_, .category first, rfl⟩
      | temporal metadata => exact first.elim
    refine ⟨head :: cells, .cons headWire ?_, by simp [headKind, kinds]⟩
    rw [headKind]; exact wire

theorem of_category {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Category.Kind} {labels : List (List (Option Value))}
    {observation : Silmaril.Formats.Feather.V2.FlatTable}
    (wire : Category.Wire framing table kinds labels observation) :
    ∃ cells, cells.map Cells.kind = kinds ∧
      Physical.Wire framing table cells (Physical.physical table.columns cells) := by
  obtain ⟨cells, layout, hKinds⟩ := columns_of_category wire.layout
  refine ⟨cells, hKinds, ?_, wire.headerPadding, layout, rfl⟩
  rw [hKinds]; exact wire.metadata

theorem not_fixed_and_variable {type : ValueType} (fixed : Fixed.fixedWidth type = true)
    (variableType : Binary.variableWidth type = true) : False := by
  cases type <;> simp_all [Fixed.fixedWidth, Binary.variableWidth, Binary.offsetWidth]

/-- At a fixed position, a column and its kind determine its cells. -/
theorem columnWire_unique {input : KBytes} {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells cells' : Cells}
    (wire : Physical.ColumnWire input numRows start column cells)
    (wire' : Physical.ColumnWire input numRows start column cells')
    (kind : cells.kind = cells'.kind) : cells = cells' := by
  cases wire with
  | fixed first =>
    cases wire' with
    | fixed second => rw [first.cells, second.cells]
    | «variable» second => exact (not_fixed_and_variable first.fixed second.variableType).elim
    | category _ => simp [Cells.kind] at kind
    | temporal _ _ _ => simp [Cells.kind] at kind
  | «variable» first =>
    cases wire' with
    | fixed second => exact (not_fixed_and_variable second.fixed first.variableType).elim
    | «variable» second => rw [first.cells, second.cells]
    | category _ => simp [Cells.kind] at kind
    | temporal _ _ _ => simp [Cells.kind] at kind
  | category first =>
    cases wire' with
    | category second =>
      simp only [Cells.kind, Category.Kind.category.injEq] at kind
      subst kind; rfl
    | _ => simp [Cells.kind] at kind
  | temporal type written first =>
    cases wire' with
    | temporal type' written' second =>
      simp only [Cells.kind, Category.Kind.temporal.injEq] at kind
      subst kind
      rw [first.cells, second.cells]
    | _ => simp [Cells.kind] at kind

/-- For given columns and kinds, the layout determines the cells. -/
theorem columnsWire_unique {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop stop' : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells cells' : List Cells},
      Physical.ColumnsWire input numRows cursor columns cells stop →
      Physical.ColumnsWire input numRows cursor columns cells' stop' →
      cells.map Cells.kind = cells'.map Cells.kind → cells = cells'
  | _, _, _, _, _, _, .nil _, .nil _, _ => rfl
  | _, _, _, _, _, _, .cons first rest, .cons first' rest', kinds => by
    simp only [List.map_cons, List.cons.injEq] at kinds
    have head := columnWire_unique first first' kinds.1
    subst head
    rw [columnsWire_unique rest rest' kinds.2]

/-- For a fixed framing, the mixed physical relation is functional: the bytes
determine the table, the tagged cells and the physical columns. -/
theorem wire_unique {input : KBytes} {framing : LegacyFraming input} {table table' : Table}
    {cells cells' : List Cells} {observation observation' : List PhysicalColumn}
    (wire : Physical.Wire framing table cells observation)
    (wire' : Physical.Wire framing table' cells' observation') :
    table = table' ∧ cells = cells' ∧ observation = observation' := by
  obtain ⟨tables, kinds⟩ := Category.MetadataAt.unique wire.metadata wire'.metadata
  subst tables
  have layout := wire'.layout
  have same := columnsWire_unique wire.layout layout kinds
  subst same
  exact ⟨rfl, rfl, wire.observed.trans wire'.observed.symm⟩

/-- Transport the fixed four-byte header padding read across equivalent trees. -/
theorem headerPadding_congr_of_equiv {input input' : KBytes}
    {framing : LegacyFraming input} {framing' : LegacyFraming input'}
    (content : input.toList = input'.toList) :
    input.read 4 4 = input'.read 4 4 := by
  apply KBytes.read_congr framing.inputWf framing'.inputWf content
  have := framing.minimumSize
  omega

end Silmaril.Proofs.Formats.Feather.V1.Physical
