module

public import Silmaril.Formats.Feather.V1.Physical.Defs
public import Silmaril.Prelude.Bytes.Equiv.Thms
import Silmaril.Formats.Feather.V1.Binary.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.PhysicalColumnCongr

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Plain
open Silmaril.Formats.Feather.V1.Fixed
open Silmaril.Formats.Feather.V1.Category
open Silmaril.Formats.Feather.V1.Physical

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

/-- Validity bits depend only on the corresponding bitmap bytes. -/
theorem validAt_congr {array : PrimitiveArray} {start index : Nat}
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
  cases htype : array.type <;> simp [htype, Fixed.fixedWidth, Plain.totalBytesOf, Plain.intWidth] at fixed ⊢

omit inputWf input'Wf content in
private theorem fixed_bool_range {array : PrimitiveArray} {start index : Nat}
    (type : array.type = .bool) (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (hindex : index < array.length) :
    start + Plain.bitmapLength array + index / 8 + 1 ≤ input.len := by
  rw [total] at span
  simp [type, Plain.totalBytesOf, Int32.paddedLength] at span ⊢
  omega

/-- Fixed-width cells, including packed booleans, are preserved on equivalent
inputs once the declared byte span is in range. -/
theorem fixed_cell_congr {array : PrimitiveArray} {start index : Nat}
    (fixed : Fixed.fixedWidth array.type = true)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (hindex : index < array.length) :
    Fixed.cellAt input array start index = Fixed.cellAt input' array start index := by
  unfold Fixed.cellAt
  have hvalid := validAt_congr (input := input) (input' := input') inputWf input'Wf content
    (span := by simpa [total] using span) hindex
  rw [hvalid]
  split
  · by_cases hbool : array.type = .bool
    · simp [hbool, Fixed.boolBit]
      have hrange := fixed_bool_range (input := input) hbool span total hindex
      rw [KBytes.read_congr inputWf input'Wf content hrange]
    · simp [Fixed.wordAt]
      have hrange := fixed_word_range (input := input) (fixed := fixed) hbool span total hindex
      rw [KBytes.read_congr inputWf input'Wf content hrange]
  · rfl

/-- A fixed-width column witness transports across equivalent bytes, keeping
exactly the same physical cells. -/
theorem fixed_columnWire_congr_of_equiv {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option Fixed.Scalar)}
    (span : start + column.values.totalBytes ≤ input.len)
    (wire : Fixed.ColumnWire input numRows start column cells) :
    Fixed.ColumnWire input' numRows start column cells := by
  refine ⟨wire.fixed, wire.encoding, wire.length, wire.offset, wire.aligned, ?_, ?_, ?_⟩
  · rw [fixed_totalBytes_congr (input := input) (input' := input') wire.fixed]
    exact wire.totalBytes
  · rw [wire.nullCount]
    apply congrArg
    apply List.filter_congr
    intro i hi
    exact congrArg (fun b => !b) <| validAt_congr (input := input) (input' := input') inputWf input'Wf content
      (span := by
        rw [wire.totalBytes] at span
        exact span)
      (hindex := by
        rw [wire.length]
        exact List.mem_range.mp hi)
  · rw [wire.cells]
    refine List.map_congr_left ?_
    intro i hi
    simpa using fixed_cell_congr (input := input) (input' := input') inputWf input'Wf content
      wire.fixed span wire.totalBytes (by
        rw [wire.length]
        exact List.mem_range.mp hi)

/-- A mixed fixed-width column witness transports across equivalent bytes,
keeping exactly the same tagged scalar cells. -/
theorem columnWire_fixed_congr_of_equiv {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option Fixed.Scalar)}
    (span : start + column.values.totalBytes ≤ input.len)
    (wire : Physical.ColumnWire input numRows start column (.fixed cells)) :
    Physical.ColumnWire input' numRows start column (.fixed cells) := by
  cases wire with
  | fixed fixedWire =>
      exact .fixed (fixed_columnWire_congr_of_equiv (input := input) (input' := input')
        inputWf input'Wf content span fixedWire)

/-- A mixed `UTF8` variable-width column witness transports across equivalent
bytes, keeping the same tagged byte cells exactly. -/
theorem columnWire_utf8_congr_of_equiv {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option ByteArray)}
    (_type : column.values.type = .utf8)
    (span : start + column.values.totalBytes ≤ input.len)
    (wire : Physical.ColumnWire input numRows start column (.variable cells)) :
    Physical.ColumnWire input' numRows start column (.variable cells) := by
  cases wire with
  | «variable» binaryWire =>
      exact .variable (Binary.ColumnWire.congr_of_equiv inputWf input'Wf content span binaryWire)

/-- A temporal mixed-column witness transports across equivalent bytes,
keeping the same temporal metadata and raw stored scalar cells exactly. -/
theorem columnWire_temporal_congr_of_equiv {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column}
    {metadata : Category.Temporal} {cells : List (Option Fixed.Scalar)}
    (span : start + Category.extent column (.temporal metadata) ≤ input.len)
    (wire : Physical.ColumnWire input numRows start column (.temporal metadata cells)) :
    Physical.ColumnWire input' numRows start column (.temporal metadata cells) := by
  cases wire with
  | temporal type written fixedWire =>
      have hspan : start + column.values.totalBytes ≤ input.len := by
        simpa [Category.extent] using span
      exact Physical.ColumnWire.temporal type written
        (fixed_columnWire_congr_of_equiv (input := input) (input' := input')
          inputWf input'Wf content hspan fixedWire)

end

end Silmaril.Proofs.Formats.Feather.V1.PhysicalColumnCongr
