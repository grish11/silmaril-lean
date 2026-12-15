module

public import Silmaril.Formats.Feather.V1.Category.Defs
public import Silmaril.Prelude.Bytes.Equiv.Thms
import Silmaril.Formats.Feather.V1.Fixed.Defs
import Silmaril.Formats.Feather.V1.Binary.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.CategoryColumnCongr

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Plain
open Silmaril.Formats.Feather.V1.Fixed
open Silmaril.Formats.Feather.V1.Binary
open Silmaril.Formats.Feather.V1.Category

section
variable {input input' : KBytes}
variable (inputWf : input.wf = true) (input'Wf : input'.wf = true)
variable (content : input ≈ input')

include inputWf input'Wf content

omit inputWf input'Wf content in
private theorem paddedLength_ge (n : Nat) : Int32.paddedLength n ≥ n := by
  simp [Int32.paddedLength]
  omega

omit inputWf input'Wf content in
private theorem bitmapLength_le_totalBytesOf (array : PrimitiveArray) (start : Nat) :
    Plain.bitmapLength array ≤ Plain.totalBytesOf input array start := by
  cases htype : array.type <;>
    simp [htype, Plain.totalBytesOf, Plain.variableBytes, Plain.bitmapLength, Int32.paddedLength] <;>
    omega

omit inputWf input'Wf content in
private theorem bitmap_read_range {array : PrimitiveArray} {start index : Nat}
    (span : start + Plain.totalBytesOf input array start ≤ input.len)
    (hindex : index < array.length) (hnull : array.nullCount ≠ 0) :
    start + index / 8 + 1 ≤ input.len := by
  have hbitmap : index / 8 + 1 ≤ Plain.bitmapLength array := by
    simp [Plain.bitmapLength, hnull, Int32.paddedLength]
    omega
  calc
    start + index / 8 + 1 ≤ start + Plain.bitmapLength array := by omega
    _ ≤ start + Plain.totalBytesOf input array start := by
      exact Nat.add_le_add_left (bitmapLength_le_totalBytesOf (input := input) array start) start
    _ ≤ input.len := span

private theorem validAt_congr {array : PrimitiveArray} {start index : Nat}
    (span : start + Plain.totalBytesOf input array start ≤ input.len)
    (hindex : index < array.length) :
    Plain.validAt input array start index = Plain.validAt input' array start index := by
  unfold Plain.validAt
  by_cases hnull : array.nullCount = 0
  · simp [hnull]
  · have hrange : start + index / 8 + 1 ≤ input.len :=
      bitmap_read_range (input := input) span hindex hnull
    rw [KBytes.read_congr inputWf input'Wf content hrange]

omit inputWf input'Wf content in
private theorem fixed_word_range {array : PrimitiveArray} {start index : Nat}
    (fixed : Fixed.fixedWidth array.type = true) (notBool : array.type ≠ .bool)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (hindex : index < array.length) :
    start + Plain.bitmapLength array + Plain.intWidth array.type * index + Plain.intWidth array.type ≤
      input.len := by
  rw [total] at span
  cases htype : array.type <;> simp [htype, Fixed.fixedWidth, Plain.totalBytesOf,
    Plain.intWidth, Int32.paddedLength] at fixed notBool span hindex ⊢ <;> omega

omit inputWf input'Wf content in
private theorem fixed_totalBytes_congr {array : PrimitiveArray} {start : Nat}
    (fixed : Fixed.fixedWidth array.type = true) :
    Plain.totalBytesOf input' array start = Plain.totalBytesOf input array start := by
  cases htype : array.type <;>
    simp [htype, Fixed.fixedWidth, Plain.totalBytesOf, Plain.intWidth] at fixed ⊢

omit inputWf input'Wf content in
private theorem fixed_of_indexType {type : ValueType} (indexType : Category.indexType type = true) :
    Fixed.fixedWidth type = true := by
  cases type <;> simp [Category.indexType, Fixed.fixedWidth] at indexType ⊢

omit inputWf input'Wf content in
private theorem indexType_not_bool {type : ValueType} (indexType : Category.indexType type = true) :
    type ≠ .bool := by
  intro h
  cases h
  simp [Category.indexType] at indexType

private theorem indexAt_congr {array : PrimitiveArray} {start index : Nat}
    (indexType : Category.indexType array.type = true)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (hindex : index < array.length) :
    Category.indexAt input array start index = Category.indexAt input' array start index := by
  have fixed : Fixed.fixedWidth array.type = true := fixed_of_indexType indexType
  have notBool : array.type ≠ .bool := indexType_not_bool indexType
  unfold Category.indexAt Category.indexWidth
  have hrange := fixed_word_range (input := input) (fixed := fixed) notBool span total hindex
  rw [KBytes.read_congr inputWf input'Wf content hrange]

omit inputWf input'Wf content in
private theorem paddedLength_aligned (n : Nat) : Int32.paddedLength n % 8 = 0 := by
  simp [Int32.paddedLength]

omit inputWf input'Wf content in
private theorem paddedLength_dvd (n : Nat) : 8 ∣ Int32.paddedLength n := by
  refine ⟨(n + 7) / 8, by simp [Int32.paddedLength, Nat.mul_comm]⟩

omit inputWf input'Wf content in
private theorem fixed_totalBytes_aligned {array : PrimitiveArray} {start : Nat}
    (fixed : Fixed.fixedWidth array.type = true) :
    Plain.totalBytesOf input array start % 8 = 0 := by
  cases htype : array.type <;> simp [htype, Fixed.fixedWidth, Plain.totalBytesOf, Plain.bitmapLength,
    Plain.intWidth] at fixed ⊢
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))
  · by_cases hnull : array.nullCount = 0
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (paddedLength_dvd _)
    · simp [hnull]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (paddedLength_dvd _) (paddedLength_dvd _))

omit inputWf input'Wf content in
private theorem levelsStart_aligned {array : PrimitiveArray} {start : Nat}
    (aligned : start % 8 = 0) (fixed : Fixed.fixedWidth array.type = true)
    (total : array.totalBytes = Plain.totalBytesOf input array start) :
    Category.levelsStart array start % 8 = 0 := by
  rw [Category.levelsStart, total]
  have htotal : Plain.totalBytesOf input array start % 8 = 0 :=
    fixed_totalBytes_aligned (input := input) fixed
  omega

omit inputWf input'Wf content in
private theorem utf8Text_eq_bytesAt {array : PrimitiveArray} {start index : Nat}
    (type : array.type = .utf8) :
    Plain.utf8Text input array start index =
      String.fromUTF8? (Binary.bytesAt input array start index) := by
  unfold Plain.utf8Text Binary.bytesAt Binary.offsetAt Plain.offsetAt Plain.dataStartOf
  simp [type, Binary.offsetWidth, Plain.offsetWordAt]

private theorem utf8Text_congr {array : PrimitiveArray} {start index : Nat}
    (type : array.type = .utf8)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (utf8 : Plain.Utf8Wire input array start)
    (hindex : index < array.length) :
    Plain.utf8Text input array start index = Plain.utf8Text input' array start index := by
  obtain ⟨offsets, _⟩ := Binary.of_utf8 type utf8
  rw [utf8Text_eq_bytesAt (input := input) (array := array) (start := start) (index := index) type,
    utf8Text_eq_bytesAt (input := input') (array := array) (start := start) (index := index) type,
    Binary.bytesAt_congr inputWf input'Wf content
      (array := array) (start := start) (index := index)
      (by simp [Binary.variableWidth, Binary.offsetWidth, type]) span total offsets hindex]

omit inputWf input'Wf content in
private theorem utf8Wire_of_binary {array : PrimitiveArray} {start : Nat}
    (type : array.type = .utf8)
    (offsets : Binary.OffsetsWire input array start)
    (text : Binary.TextWire input array start) :
    Plain.Utf8Wire input array start := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [type, Plain.offsetAt, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using
      offsets.first
  · intro i hi
    simpa [type, Plain.offsetAt, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using
      offsets.signed i hi
  · intro i hi
    simpa [type, Plain.offsetAt, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using
      offsets.monotone i hi
  · intro i hi valid
    have htext := text (by simp [Binary.textual, type]) i hi valid
    simpa [utf8Text_eq_bytesAt (input := input) (array := array) (start := start) (index := i) type] using
      htext

omit inputWf input'Wf content in
private theorem levels_binaryWire {numRows start : Nat} {column : Silmaril.Formats.Feather.V1.Column}
    {metadata : Category.Levels} {cells : List (Option Value)}
    (wire : Category.CategoryColumnWire input numRows start column metadata cells) :
    Binary.ColumnWire input metadata.levels.length (Category.levelsStart column.values start)
      { name := "", values := metadata.levels, userMetadata := "" }
      ((List.range metadata.levels.length).map
        (Binary.cellAt input metadata.levels (Category.levelsStart column.values start))) := by
  obtain ⟨offsets, text⟩ := Binary.of_utf8 wire.levelsType wire.levelsUtf8
  have fixed : Fixed.fixedWidth column.values.type = true := fixed_of_indexType wire.indexType
  refine ⟨by simp [Binary.variableWidth, Binary.offsetWidth, wire.levelsType], wire.levelsEncoding,
    rfl, wire.levelsOffset,
    levelsStart_aligned (input := input) (array := column.values) wire.aligned fixed wire.totalBytes,
    wire.levelsTotal, offsets, text, ?_, rfl⟩
  dsimp
  have hnil : (List.filter (fun _ => false) (List.range metadata.levels.length)) = [] := by
    simp
  simp [wire.levelsNullFree, Plain.validAt, hnil]

private theorem categoryCell_congr {numRows start : Nat} {column : Silmaril.Formats.Feather.V1.Column}
    {metadata : Category.Levels} {cells : List (Option Value)} {index : Nat}
    (span : start + Category.extent column (.category metadata) ≤ input.len)
    (wire : Category.CategoryColumnWire input numRows start column metadata cells)
    (hindex : index < numRows) :
    Category.categoryCell input column.values metadata.levels start index =
      Category.categoryCell input' column.values metadata.levels start index := by
  have hspan : start + column.values.totalBytes ≤ input.len := by
    have := span
    simp [Category.extent] at this
    omega
  have hlevelSpan : Category.levelsStart column.values start + metadata.levels.totalBytes ≤ input.len := by
    simpa [Category.levelsStart, Category.extent, Nat.add_assoc] using span
  have hindexArray : index < column.values.length := by
    rw [wire.length]
    exact hindex
  have hvalidSpan : start + Plain.totalBytesOf input column.values start ≤ input.len := by
    rw [← wire.totalBytes]
    exact hspan
  have hvalid := validAt_congr (input := input) (input' := input') inputWf input'Wf content
    (span := hvalidSpan) hindexArray
  unfold Category.categoryCell
  by_cases valid : Plain.validAt input column.values start index = true
  · have valid' : Plain.validAt input' column.values start index = true := by
      simpa [hvalid] using valid
    simp [valid, valid']
    have bounds := wire.indices index hindex valid
    rw [utf8Text_congr (input := input) (input' := input') inputWf input'Wf content
      wire.levelsType hlevelSpan wire.levelsTotal wire.levelsUtf8 bounds.2]
    rw [indexAt_congr (input := input) (input' := input') inputWf input'Wf content
      wire.indexType hspan wire.totalBytes hindexArray]
  · have valid' : ¬ Plain.validAt input' column.values start index = true := by
      simpa [hvalid] using valid
    simp [valid, valid']

/-- A categorical column witness transports across well-formed,
content-equivalent inputs with the same metadata and projected category cells. -/
theorem categoryColumnWire_congr_of_equiv {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column}
    {metadata : Category.Levels} {cells : List (Option Value)}
    (span : start + Category.extent column (.category metadata) ≤ input.len)
    (wire : Category.CategoryColumnWire input numRows start column metadata cells) :
    Category.CategoryColumnWire input' numRows start column metadata cells := by
  have hspan : start + column.values.totalBytes ≤ input.len := by
    have := span
    simp [Category.extent] at this
    omega
  have hlevelSpan : Category.levelsStart column.values start + metadata.levels.totalBytes ≤ input.len := by
    simpa [Category.levelsStart, Category.extent, Nat.add_assoc] using span
  have fixed : Fixed.fixedWidth column.values.type = true := fixed_of_indexType wire.indexType
  let levelColumn : Silmaril.Formats.Feather.V1.Column :=
    { name := "", values := metadata.levels, userMetadata := "" }
  have levelsWire := levels_binaryWire (input := input) (column := column) (metadata := metadata) wire
  have levelsWire' := Binary.ColumnWire.congr_of_equiv inputWf input'Wf content
    (column := levelColumn) (start := Category.levelsStart column.values start)
    (numRows := metadata.levels.length) hlevelSpan levelsWire
  refine ⟨wire.indexType, wire.encoding, wire.length, wire.offset, wire.aligned, ?_, ?_, ?_,
    wire.levelsType, wire.levelsEncoding, wire.levelsNullFree, wire.levelsOffset, ?_, ?_, ?_⟩
  · rw [fixed_totalBytes_congr (input := input) (input' := input') fixed]
    exact wire.totalBytes
  · rw [wire.nullCount]
    apply congrArg
    apply List.filter_congr
    intro i hi
    exact congrArg (fun b => !b) <| validAt_congr (input := input) (input' := input')
      inputWf input'Wf content
      (span := by simpa [wire.totalBytes] using hspan)
      (hindex := by rw [wire.length]; exact List.mem_range.mp hi)
  · intro i hi valid
    have validInput : Plain.validAt input column.values start i = true := by
      have same := validAt_congr (input := input) (input' := input') inputWf input'Wf content
        (span := by simpa [wire.totalBytes] using hspan)
        (hindex := by rw [wire.length]; exact hi)
      rw [← same] at valid
      exact valid
    have bounds := wire.indices i hi validInput
    constructor
    · rw [← indexAt_congr (input := input) (input' := input') inputWf input'Wf content
        wire.indexType hspan wire.totalBytes (by rw [wire.length]; exact hi)]
      exact bounds.1
    · rw [← indexAt_congr (input := input) (input' := input') inputWf input'Wf content
        wire.indexType hspan wire.totalBytes (by rw [wire.length]; exact hi)]
      exact bounds.2
  · have htotal := levelsWire'.totalBytes
    dsimp [levelColumn] at htotal
    exact htotal
  · exact utf8Wire_of_binary wire.levelsType levelsWire'.offsets levelsWire'.text
  · rw [wire.cells]
    refine List.map_congr_left ?_
    intro i hi
    exact categoryCell_congr (input := input) (input' := input') inputWf input'Wf content
      span wire (List.mem_range.mp hi)

end

end Silmaril.Proofs.Formats.Feather.V1.CategoryColumnCongr
