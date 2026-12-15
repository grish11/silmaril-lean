module

public import Silmaril.Formats.Feather.V1.Category.Defs
import Silmaril.Formats.Feather.V1.FlatBuffers.Thms
import Silmaril.Formats.Feather.V1.Metadata.Thms
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffers
import Silmaril.Proofs.Formats.Feather.V1.Metadata
import Silmaril.Proofs.Formats.Feather.V1.Category
import Init.Omega

public section

/-! Completeness of the CATEGORY-profile metadata reader: every witness of
`Category.MetadataAt` is the reader's output. With `readMetadata_sound` this
makes the relation functional in the framed metadata bytes. -/

namespace Silmaril.Proofs.Formats.Feather.V1.CategoryComplete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.FlatBuffers Silmaril.Formats.Feather.V1.Category
open Silmaril.Proofs.Formats.Feather.V1.FlatBuffers (bind_ok pure_ok)

theorem checkCode_true {condition : Bool} {error : Silmaril.Formats.Feather.V1.Error}
    (h : condition = true) : checkCode condition error = .ok () := by
  simp [checkCode, h]

theorem requireSome_some {α : Type} {a : α} : requireSome (some a) = .ok a := rfl

theorem readCategory_complete {bytes : KBytes} {table : FBTable} {metadata : Levels}
    (wire : TableAt bytes table) (fields : CategoryTable bytes table metadata) :
    readCategory bytes table.start = .ok metadata := by
  have hStop := wire.objectBounds.2
  obtain ⟨position, hRef, hLevels⟩ := fields.levels
  obtain ⟨code, hCode, hLe, hOrdered⟩ := fields.ordered
  simp only [readCategory, bind_ok]
  refine ⟨table, (readFBTable_ok_iff _ _ _).mpr ⟨rfl, wire⟩, (),
    Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr fields.shape, some position,
    (reference_ok_iff _ _ _ _).mpr hRef, position, rfl, metadata.levels,
    (Metadata.readPrimitiveArray_ok_iff _ _ _).mpr hLevels, code,
    (scalar_ok_iff _ _ _ _ _ hStop).mpr hCode, (), checkCode_true (by simpa using hLe), ?_⟩
  rw [← hOrdered]
  rfl

theorem readTimeUnit_complete {bytes : KBytes} {table : FBTable} {unit : Nat}
    (wire : TableAt bytes table) (field : ScalarField bytes table 0 1 unit) (bound : unit ≤ 3) :
    readTimeUnit bytes table = .ok unit := by
  simp only [readTimeUnit, bind_ok]
  exact ⟨unit, (scalar_ok_iff _ _ _ _ _ wire.objectBounds.2).mpr field, (),
    checkCode_true (by simpa using bound), rfl⟩

theorem readTemporalTable_complete {bytes : KBytes} {table : FBTable} {metadata : Temporal}
    (wire : TableAt bytes table) (fields : TemporalTable bytes table metadata) :
    readTemporalTable bytes table metadata.tag = .ok metadata := by
  cases metadata with
  | timestamp unit timezone =>
    obtain ⟨shape, field, bound, zone⟩ := fields
    simp only [Temporal.tag, readTemporalTable, bind_ok]
    exact ⟨(), Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr shape, unit,
      readTimeUnit_complete wire field bound, timezone,
      (optionalString_ok_iff _ _ _ _).mpr zone, rfl⟩
  | date =>
    simp only [Temporal.tag, readTemporalTable, bind_ok]
    exact ⟨(), Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr fields, rfl⟩
  | time unit =>
    obtain ⟨shape, field, bound⟩ := fields
    simp only [Temporal.tag, readTemporalTable, bind_ok]
    exact ⟨(), Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr shape, unit,
      readTimeUnit_complete wire field bound, rfl⟩

theorem Temporal.tag_range (metadata : Temporal) : 2 ≤ metadata.tag ∧ metadata.tag ≤ 4 := by
  cases metadata <;> simp [Temporal.tag]

/-- The tagged branch of the union reader, once the tag slot is stored. -/
theorem readTaggedUnion_complete {bytes : KBytes} {table : FBTable} {kind : Kind}
    (wire : TableAt bytes table) (union : UnionWire bytes table kind) {tag : Nat}
    (field : ScalarField bytes table 2 1 tag)
    (tagOf : match kind with
      | .plain => tag = 0
      | .category _ => tag = 1
      | .temporal metadata => tag = metadata.tag) :
    readTaggedUnion bytes table = .ok kind := by
  have hStop := wire.objectBounds.2
  have readTag : scalar bytes table 2 1 = .ok tag := (scalar_ok_iff _ _ _ _ _ hStop).mpr field
  simp only [readTaggedUnion, bind_ok]
  refine ⟨tag, readTag, ?_⟩
  cases kind with
  | plain =>
    simp only at tagOf
    subst tagOf
    simp only [ite_true]
    rw [(absent_ok_iff _ _ _).mpr union.2]
    rfl
  | category metadata =>
    simp only at tagOf
    subst tagOf
    obtain ⟨_, position, hRef, category, start, categoryWire, fields⟩ := union
    simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, readCategoryUnion, bind_ok]
    subst start
    exact ⟨1, readTag, (), rfl, some category.start, (reference_ok_iff _ _ _ _).mpr hRef,
      category.start, rfl, metadata, readCategory_complete categoryWire fields, rfl⟩
  | temporal metadata =>
    simp only at tagOf
    subst tagOf
    obtain ⟨lo, hi⟩ := Temporal.tag_range metadata
    obtain ⟨_, position, hRef, member, start, memberWire, fields⟩ := union
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [readTemporalUnion, bind_ok]
    subst start
    exact ⟨(), checkCode_true (by simp; omega), some member.start,
      (reference_ok_iff _ _ _ _).mpr hRef, member.start, rfl, member,
      (readFBTable_ok_iff _ _ _).mpr ⟨rfl, memberWire⟩, metadata,
      readTemporalTable_complete memberWire fields, rfl⟩

theorem union_tag {bytes : KBytes} {table : FBTable} {kind : Kind}
    (union : UnionWire bytes table kind) :
    ∃ tag, ScalarField bytes table 2 1 tag ∧ (match kind with
      | .plain => tag = 0
      | .category _ => tag = 1
      | .temporal metadata => tag = metadata.tag) := by
  cases kind with
  | plain => exact ⟨0, union.1, rfl⟩
  | category _ => exact ⟨1, union.1, rfl⟩
  | temporal metadata => exact ⟨metadata.tag, union.1, rfl⟩

theorem readUnion_complete {bytes : KBytes} {table : FBTable} {kind : Kind}
    (wire : TableAt bytes table) (union : UnionWire bytes table kind) :
    readUnion bytes table = .ok kind := by
  obtain ⟨tag, field, tagOf⟩ := union_tag union
  unfold readUnion
  cases field with
  | default slot =>
    rw [(slot_ok_iff _ _ _ _ _).mpr slot]
    cases kind with
    | plain =>
      simp only
      rw [(absent_ok_iff _ _ _).mpr union.2]
      rfl
    | category _ => simp at tagOf
    | temporal metadata =>
      have := (Temporal.tag_range metadata).1
      simp only at tagOf
      omega
  | stored slot =>
    rw [(slot_ok_iff _ _ _ _ _).mpr slot]
    exact readTaggedUnion_complete wire union (.stored slot) tagOf

theorem readColumnKind_complete {bytes : KBytes} {position : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {kind : Kind}
    (at_ : ColumnAt bytes position column kind) :
    readColumnKind bytes position = .ok (column, kind) := by
  obtain ⟨table, rfl, wire, fields⟩ := at_
  obtain ⟨values, hRef, hValues⟩ := fields.values
  simp only [readColumnKind, bind_ok]
  exact ⟨table, (readFBTable_ok_iff _ _ _).mpr ⟨rfl, wire⟩, (),
    Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr fields.shape, kind,
    readUnion_complete wire fields.union, some values, (reference_ok_iff _ _ _ _).mpr hRef,
    values, rfl, column.name, (optionalString_ok_iff _ _ _ _).mpr fields.name, column.values,
    (Metadata.readPrimitiveArray_ok_iff _ _ _).mpr hValues, column.userMetadata,
    (optionalString_ok_iff _ _ _ _).mpr fields.userMetadata, rfl⟩

theorem readColumnKinds_complete (bytes : KBytes) (first : Nat) :
    ∀ (pairs : List (Silmaril.Formats.Feather.V1.Column × Kind)) (index : Nat),
      (∀ k (h : k < pairs.length), ∃ target,
        UOffset bytes (first + 4 * (index + k)) target ∧
          ColumnAt bytes target pairs[k].1 pairs[k].2) →
      readColumnKinds bytes first index pairs.length = .ok pairs
  | [], _, _ => rfl
  | (column, kind) :: pairs, index, elems => by
    obtain ⟨target, hTarget, hColumn⟩ := elems 0 (by simp)
    have rest := readColumnKinds_complete bytes first pairs (index + 1) (by
      intro k hk
      obtain ⟨target', hTarget', hColumn'⟩ := elems (k + 1) (by simp; omega)
      refine ⟨target', ?_, by simpa using hColumn'⟩
      have : first + 4 * (index + 1 + k) = first + 4 * (index + (k + 1)) := by omega
      rw [this]; exact hTarget')
    simp only [List.length_cons, readColumnKinds, bind_ok]
    refine ⟨target, (target_ok_iff _ _ _).mpr ?_, (column, kind),
      readColumnKind_complete hColumn, pairs, rest, rfl⟩
    have : first + index * 4 = first + 4 * (index + 0) := by omega
    rw [this]; exact hTarget

theorem readMetadata_complete {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} (rel : Category.MetadataAt framing table kinds) :
    readMetadata framing = .ok (table, kinds) := by
  obtain ⟨root, hRoot, wire, fields⟩ := rel
  have hStop := wire.objectBounds.2
  obtain ⟨first, hVector, hLength, hColumns⟩ := fields.columns
  have zipLength : (table.columns.zip kinds).length = table.columns.length := by
    simp [hLength]
  have hPairs := readColumnKinds_complete framing.metadataBytes first (table.columns.zip kinds) 0
    (by
      intro k hk
      have hk' : k < table.columns.length := by omega
      have hk'' : k < kinds.length := by omega
      obtain ⟨target, hTarget, hColumn⟩ := hColumns k hk' hk''
      exact ⟨target, by simpa using hTarget, by simpa using hColumn⟩)
  rw [zipLength] at hPairs
  simp only [readMetadata, bind_ok]
  refine ⟨root.start, (target_ok_iff _ _ _).mpr hRoot, root,
    (readFBTable_ok_iff _ _ _).mpr ⟨rfl, wire⟩, (),
    Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr fields.shape, table.version,
    (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.version, (),
    checkCode_true (by simp [fields.versionSupported]), (first, table.columns.length),
    (vector_ok_iff _ _ _ _ _ _).mpr hVector, table.description,
    (optionalString_ok_iff _ _ _ _).mpr fields.description, table.numRows,
    (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.numRows, table.columns.zip kinds, hPairs,
    table.metadata, (optionalString_ok_iff _ _ _ _).mpr fields.metadata, ?_⟩
  simp only [pure_ok, Prod.mk.injEq]
  have fsts : (table.columns.zip kinds).map Prod.fst = table.columns :=
    List.map_fst_zip (by omega)
  have snds : (table.columns.zip kinds).map Prod.snd = kinds :=
    List.map_snd_zip (by omega)
  rw [fsts, snds]
  exact ⟨rfl, rfl⟩

private theorem mapOk {ε α β : Type} (f : α → β) (a : α) :
    f <$> (Except.ok a : Except ε α) = .ok (f a) := by
  rfl

private theorem mapErrorOk {ε ε' α : Type} (f : ε → ε') (a : α) :
    Except.mapError f (Except.ok a : Except ε α) = .ok a := by
  rfl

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
  simp [Plain.checkUtf8, Plain.ensure, Proofs.Formats.Feather.V1.Category.bindOk,
    hFirst, hSigned, hMonotone, hText]

private theorem plain_checkText_complete {input : KBytes} {numRows start index : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option Value)}
    (wire : Plain.ColumnWire input numRows start column cells) :
    Plain.checkText input column.values start index = .ok () := by
  by_cases utf8 : column.values.type = .utf8
  · have checked : Plain.checkUtf8 input column.values start index = .ok () :=
      plain_checkUtf8_complete (index := index) (wire.utf8 utf8)
    simp [Plain.checkText, utf8, checked]
  · simp [Plain.checkText, utf8]

private theorem plain_checkColumn_complete {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option Value)}
    (wire : Plain.ColumnWire input numRows cursor column cells) :
    Plain.checkColumn input numRows index cursor column = .ok cells := by
  have text : Plain.checkText input column.values cursor index = .ok () :=
    plain_checkText_complete (index := index) wire
  simp [Plain.checkColumn, Plain.ensure, Proofs.Formats.Feather.V1.Category.bindOk, mapOk,
    wire.admittedType, wire.encoding, wire.length, wire.offset, wire.aligned, wire.totalBytes,
    text, wire.nullCount, wire.cells]

private theorem checkCategoryColumn_complete {input : KBytes}
    {numRows index cursor : Nat} {column : Silmaril.Formats.Feather.V1.Column}
    {metadata : Levels} {cells : List (Option Value)}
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
  simp [Category.checkCategoryColumn, Category.ensure, Proofs.Formats.Feather.V1.Category.bindOk,
    mapOk, mapErrorOk, hIndex, hBounds, hLevels, utf8, wire.cells]

private theorem checkColumnKind_complete {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {kind : Kind} {cells : List (Option Value)}
    (wire : Category.ColumnWire input numRows cursor column kind cells) :
    Category.checkColumnKind input numRows index cursor column kind = .ok cells := by
  cases kind with
  | plain =>
      have checked := plain_checkColumn_complete (index := index) wire
      simp [Category.checkColumnKind, mapErrorOk, checked]
  | category metadata =>
      exact checkCategoryColumn_complete (index := index) wire
  | temporal metadata =>
      cases wire

private theorem checkColumns_complete {input : KBytes} {numRows : Nat}
    {cursor stop index : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
    {kinds : List Kind} {cells : List (List (Option Value))}
    (wire : Category.ColumnsWire input numRows cursor columns kinds cells stop) :
    Category.checkColumns input stop numRows index cursor columns kinds = .ok cells := by
  induction wire generalizing index with
  | nil cursor =>
      simp [Category.checkColumns]
  | @cons cursor stop column columns kind kinds cells rest head tail ih =>
      have checkedHead := checkColumnKind_complete (index := index) head
      have checkedTail := ih (index := index + 1)
      simp [Category.checkColumns, Proofs.Formats.Feather.V1.Category.bindOk, mapOk,
        checkedHead, checkedTail]

/-- Every CATEGORY-profile witness is accepted by `readFile`, with exactly its
metadata table, per-column kinds and ordered flat-table observation. Together
with `readFile_sound`, this gives the reader / relation correspondence for the
supported V1 table profile. Temporal metadata stay excluded because
`Category.Wire` has no temporal column case. -/
theorem readFile_complete {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} {columns : List (List (Option Value))}
    {observation : Silmaril.Formats.Feather.V2.FlatTable}
    (wire : Category.Wire framing table kinds columns observation) :
    Category.readFile framing = .ok (table, kinds, observation) := by
  have metadata := readMetadata_complete wire.metadata
  have cells := checkColumns_complete (index := 0) wire.layout
  have obsEq :
      { fields := (table.columns.zip kinds).map fun pair => Category.fieldOf pair.1 pair.2
        rows := Body.rowsOfColumns table.numRows columns } = observation := by
    cases observation with
    | mk fields rows =>
        simp
        exact ⟨wire.fields.symm, wire.rows.symm⟩
  simp [Category.readFile, Category.ensure, Proofs.Formats.Feather.V1.Category.bindOk,
    mapOk, mapErrorOk, metadata, wire.headerPadding, cells, obsEq]

end Silmaril.Proofs.Formats.Feather.V1.CategoryComplete
