module

public import Silmaril.Formats.Feather.V1.Binary.Defs
public import Silmaril.Prelude.Bytes.Equiv.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.BinaryCongr

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Plain
open Silmaril.Formats.Feather.V1.Binary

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
private theorem variableWidth_cases {type : ValueType} (h : Binary.variableWidth type = true) :
    type = .utf8 ∨ type = .binary ∨ type = .largeUtf8 ∨ type = .largeBinary := by
  cases type <;> simp [Binary.variableWidth, Binary.offsetWidth] at h
  · exact Or.inl rfl
  · exact Or.inr <| Or.inl rfl
  · exact Or.inr <| Or.inr <| Or.inl rfl
  · exact Or.inr <| Or.inr <| Or.inr rfl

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
private theorem stepwise_monotone {f : Nat → Nat} {bound : Nat}
    (step : ∀ i, i < bound → f i ≤ f (i + 1)) :
    ∀ {i j}, i ≤ j → j ≤ bound → f i ≤ f j := by
  have aux : ∀ d i, i + d ≤ bound → f i ≤ f (i + d) := by
    intro d
    induction d with
    | zero =>
        intro i _
        simp
    | succ d ih =>
        intro i hib
        have hstep : f i ≤ f (i + 1) := step i (by omega)
        have hrest : f (i + 1) ≤ f ((i + 1) + d) := ih (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.le_trans hstep hrest
  intro i j hij hj
  let d := j - i
  have hd : j = i + d := by
    dsimp [d]
    omega
  rw [hd]
  exact aux d i (by omega)

omit inputWf input'Wf content in
private theorem offsetsWire_monotone_all {array : PrimitiveArray} {start : Nat}
    (wire : Binary.OffsetsWire input array start) :
    ∀ {i j}, i ≤ j → j ≤ array.length → Binary.offsetAt input array start i ≤ Binary.offsetAt input array start j :=
  stepwise_monotone (f := fun i => Binary.offsetAt input array start i) (bound := array.length)
    wire.monotone

private theorem offsetAt_congr {array : PrimitiveArray} {start index : Nat}
    (variableType : Binary.variableWidth array.type = true)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (hindex : index ≤ array.length) :
    Binary.offsetAt input array start index = Binary.offsetAt input' array start index := by
  have hspan : start + Plain.totalBytesOf input array start ≤ input.len := by
    simpa [total] using span
  rcases variableWidth_cases variableType with htype | htype | htype | htype
  · have htotal' :
        start +
            (Plain.bitmapLength array + Int32.paddedLength (4 * (array.length + 1)) +
              Int32.paddedLength (Plain.offsetWordAt 4 input array start array.length)) ≤
          input.len := by
      simpa [htype, Plain.totalBytesOf, Plain.variableBytes, Plain.offsetWordAt] using hspan
    have htotal :
        start + Plain.bitmapLength array + Int32.paddedLength (4 * (array.length + 1)) +
            Int32.paddedLength (Plain.offsetWordAt 4 input array start array.length) ≤
          input.len := by
      omega
    have hrange : Plain.offsetsStart array start + 4 * index + 4 ≤ input.len := by
      calc
        Plain.offsetsStart array start + 4 * index + 4 ≤ Plain.dataStartAt 4 array start := by
          simp [Plain.dataStartAt, Plain.offsetsStart, Int32.paddedLength]
          have hpad : 4 * (array.length + 1) ≤ Int32.paddedLength (4 * (array.length + 1)) :=
            paddedLength_ge (4 * (array.length + 1))
          omega
        _ ≤ input.len := by
          simp [Plain.dataStartAt, Plain.offsetsStart]
          omega
    simpa [htype, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using
      KBytes.read_congr inputWf input'Wf content hrange
  · have htotal' :
        start +
            (Plain.bitmapLength array + Int32.paddedLength (4 * (array.length + 1)) +
              Int32.paddedLength (Plain.offsetWordAt 4 input array start array.length)) ≤
          input.len := by
      simpa [htype, Plain.totalBytesOf, Plain.variableBytes, Plain.offsetWordAt] using hspan
    have htotal :
        start + Plain.bitmapLength array + Int32.paddedLength (4 * (array.length + 1)) +
            Int32.paddedLength (Plain.offsetWordAt 4 input array start array.length) ≤
          input.len := by
      omega
    have hrange : Plain.offsetsStart array start + 4 * index + 4 ≤ input.len := by
      calc
        Plain.offsetsStart array start + 4 * index + 4 ≤ Plain.dataStartAt 4 array start := by
          simp [Plain.dataStartAt, Plain.offsetsStart, Int32.paddedLength]
          have hpad : 4 * (array.length + 1) ≤ Int32.paddedLength (4 * (array.length + 1)) :=
            paddedLength_ge (4 * (array.length + 1))
          omega
        _ ≤ input.len := by
          simp [Plain.dataStartAt, Plain.offsetsStart]
          omega
    simpa [htype, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using
      KBytes.read_congr inputWf input'Wf content hrange
  · have htotal' :
        start +
            (Plain.bitmapLength array + Int32.paddedLength (8 * (array.length + 1)) +
              Int32.paddedLength (Plain.offsetWordAt 8 input array start array.length)) ≤
          input.len := by
      simpa [htype, Plain.totalBytesOf, Plain.variableBytes, Plain.offsetWordAt] using hspan
    have htotal :
        start + Plain.bitmapLength array + Int32.paddedLength (8 * (array.length + 1)) +
            Int32.paddedLength (Plain.offsetWordAt 8 input array start array.length) ≤
          input.len := by
      omega
    have hrange : Plain.offsetsStart array start + 8 * index + 8 ≤ input.len := by
      calc
        Plain.offsetsStart array start + 8 * index + 8 ≤ Plain.dataStartAt 8 array start := by
          simp [Plain.dataStartAt, Plain.offsetsStart, Int32.paddedLength]
          have hpad : 8 * (array.length + 1) ≤ Int32.paddedLength (8 * (array.length + 1)) :=
            paddedLength_ge (8 * (array.length + 1))
          omega
        _ ≤ input.len := by
          simp [Plain.dataStartAt, Plain.offsetsStart]
          omega
    simpa [htype, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using
      KBytes.read_congr inputWf input'Wf content hrange
  · have htotal' :
        start +
            (Plain.bitmapLength array + Int32.paddedLength (8 * (array.length + 1)) +
              Int32.paddedLength (Plain.offsetWordAt 8 input array start array.length)) ≤
          input.len := by
      simpa [htype, Plain.totalBytesOf, Plain.variableBytes, Plain.offsetWordAt] using hspan
    have htotal :
        start + Plain.bitmapLength array + Int32.paddedLength (8 * (array.length + 1)) +
            Int32.paddedLength (Plain.offsetWordAt 8 input array start array.length) ≤
          input.len := by
      omega
    have hrange : Plain.offsetsStart array start + 8 * index + 8 ≤ input.len := by
      calc
        Plain.offsetsStart array start + 8 * index + 8 ≤ Plain.dataStartAt 8 array start := by
          simp [Plain.dataStartAt, Plain.offsetsStart, Int32.paddedLength]
          have hpad : 8 * (array.length + 1) ≤ Int32.paddedLength (8 * (array.length + 1)) :=
            paddedLength_ge (8 * (array.length + 1))
          omega
        _ ≤ input.len := by
          simp [Plain.dataStartAt, Plain.offsetsStart]
          omega
    simpa [htype, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using
      KBytes.read_congr inputWf input'Wf content hrange

omit inputWf input'Wf content in
private theorem bytes_end_range {array : PrimitiveArray} {start index : Nat}
    (variableType : Binary.variableWidth array.type = true)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (offsets : Binary.OffsetsWire input array start) (hindex : index < array.length) :
    Plain.dataStartAt (Binary.offsetWidth array.type) array start +
      Binary.offsetAt input array start (index + 1) ≤ input.len := by
  have hspan : start + Plain.totalBytesOf input array start ≤ input.len := by
    simpa [total] using span
  have hlast : Binary.offsetAt input array start (index + 1) ≤ Binary.offsetAt input array start array.length := by
    exact offsetsWire_monotone_all (input := input) offsets (by omega) (by omega)
  have hpad : Binary.offsetAt input array start array.length ≤
      Int32.paddedLength (Binary.offsetAt input array start array.length) :=
    paddedLength_ge _
  rcases variableWidth_cases variableType with htype | htype | htype | htype
  · have htotal' :
        start +
            (Plain.bitmapLength array + Int32.paddedLength (4 * (array.length + 1)) +
              Int32.paddedLength (Binary.offsetAt input array start array.length)) ≤
          input.len := by
      simpa [htype, Plain.totalBytesOf, Plain.variableBytes, Binary.offsetAt, Binary.offsetWidth,
        Plain.offsetWordAt] using hspan
    have htotal :
        start + Plain.bitmapLength array + Int32.paddedLength (4 * (array.length + 1)) +
            Int32.paddedLength (Binary.offsetAt input array start array.length) ≤
          input.len := by
      omega
    have hdata : Plain.dataStartAt 4 array start + Binary.offsetAt input array start (index + 1) ≤
        input.len := by
      simp [Plain.dataStartAt, Plain.offsetsStart]
      omega
    simpa [htype, Binary.offsetWidth] using hdata
  · have htotal' :
        start +
            (Plain.bitmapLength array + Int32.paddedLength (4 * (array.length + 1)) +
              Int32.paddedLength (Binary.offsetAt input array start array.length)) ≤
          input.len := by
      simpa [htype, Plain.totalBytesOf, Plain.variableBytes, Binary.offsetAt, Binary.offsetWidth,
        Plain.offsetWordAt] using hspan
    have htotal :
        start + Plain.bitmapLength array + Int32.paddedLength (4 * (array.length + 1)) +
            Int32.paddedLength (Binary.offsetAt input array start array.length) ≤
          input.len := by
      omega
    have hdata : Plain.dataStartAt 4 array start + Binary.offsetAt input array start (index + 1) ≤
        input.len := by
      simp [Plain.dataStartAt, Plain.offsetsStart]
      omega
    simpa [htype, Binary.offsetWidth] using hdata
  · have htotal' :
        start +
            (Plain.bitmapLength array + Int32.paddedLength (8 * (array.length + 1)) +
              Int32.paddedLength (Binary.offsetAt input array start array.length)) ≤
          input.len := by
      simpa [htype, Plain.totalBytesOf, Plain.variableBytes, Binary.offsetAt, Binary.offsetWidth,
        Plain.offsetWordAt] using hspan
    have htotal :
        start + Plain.bitmapLength array + Int32.paddedLength (8 * (array.length + 1)) +
            Int32.paddedLength (Binary.offsetAt input array start array.length) ≤
          input.len := by
      omega
    have hdata : Plain.dataStartAt 8 array start + Binary.offsetAt input array start (index + 1) ≤
        input.len := by
      simp [Plain.dataStartAt, Plain.offsetsStart]
      omega
    simpa [htype, Binary.offsetWidth] using hdata
  · have htotal' :
        start +
            (Plain.bitmapLength array + Int32.paddedLength (8 * (array.length + 1)) +
              Int32.paddedLength (Binary.offsetAt input array start array.length)) ≤
          input.len := by
      simpa [htype, Plain.totalBytesOf, Plain.variableBytes, Binary.offsetAt, Binary.offsetWidth,
        Plain.offsetWordAt] using hspan
    have htotal :
        start + Plain.bitmapLength array + Int32.paddedLength (8 * (array.length + 1)) +
            Int32.paddedLength (Binary.offsetAt input array start array.length) ≤
          input.len := by
      omega
    have hdata : Plain.dataStartAt 8 array start + Binary.offsetAt input array start (index + 1) ≤
        input.len := by
      simp [Plain.dataStartAt, Plain.offsetsStart]
      omega
    simpa [htype, Binary.offsetWidth] using hdata

private theorem totalBytesOf_congr {array : PrimitiveArray} {start : Nat}
    (variableType : Binary.variableWidth array.type = true)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start) :
    Plain.totalBytesOf input' array start = Plain.totalBytesOf input array start := by
  have hlast := offsetAt_congr (input := input) (input' := input') inputWf input'Wf content
    variableType span total (show array.length ≤ array.length by omega)
  rcases variableWidth_cases variableType with htype | htype | htype | htype
  · have hlast' : input.read (Plain.offsetsStart array start + 4 * array.length) 4 =
        input'.read (Plain.offsetsStart array start + 4 * array.length) 4 := by
      simpa [htype, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using hlast
    simp [htype, Plain.totalBytesOf, Plain.variableBytes, Plain.offsetWordAt]
    exact congrArg Int32.paddedLength hlast'.symm
  · have hlast' : input.read (Plain.offsetsStart array start + 4 * array.length) 4 =
        input'.read (Plain.offsetsStart array start + 4 * array.length) 4 := by
      simpa [htype, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using hlast
    simp [htype, Plain.totalBytesOf, Plain.variableBytes, Plain.offsetWordAt]
    exact congrArg Int32.paddedLength hlast'.symm
  · have hlast' : input.read (Plain.offsetsStart array start + 8 * array.length) 8 =
        input'.read (Plain.offsetsStart array start + 8 * array.length) 8 := by
      simpa [htype, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using hlast
    simp [htype, Plain.totalBytesOf, Plain.variableBytes, Plain.offsetWordAt]
    exact congrArg Int32.paddedLength hlast'.symm
  · have hlast' : input.read (Plain.offsetsStart array start + 8 * array.length) 8 =
        input'.read (Plain.offsetsStart array start + 8 * array.length) 8 := by
      simpa [htype, Binary.offsetAt, Binary.offsetWidth, Plain.offsetWordAt] using hlast
    simp [htype, Plain.totalBytesOf, Plain.variableBytes, Plain.offsetWordAt]
    exact congrArg Int32.paddedLength hlast'.symm

/-- The bytes of one valid variable-width slot depend only on the shared bytes
inside the declared column span, not on the `KBytes` tree shape. -/
theorem bytesAt_congr {array : PrimitiveArray} {start index : Nat}
    (variableType : Binary.variableWidth array.type = true)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (offsets : Binary.OffsetsWire input array start) (hindex : index < array.length) :
    Binary.bytesAt input array start index = Binary.bytesAt input' array start index := by
  have hlo := offsetAt_congr (input := input) (input' := input') inputWf input'Wf content
    variableType span total (show index ≤ array.length by omega)
  have hhi := offsetAt_congr (input := input) (input' := input') inputWf input'Wf content
    variableType span total (show index + 1 ≤ array.length by omega)
  have hmono : Binary.offsetAt input array start index ≤ Binary.offsetAt input array start (index + 1) :=
    offsets.monotone index hindex
  have hslice :
      Plain.dataStartAt (Binary.offsetWidth array.type) array start +
        Binary.offsetAt input array start index +
          (Binary.offsetAt input array start (index + 1) - Binary.offsetAt input array start index)
        ≤ input.len := by
    have hend := bytes_end_range (input := input) (variableType := variableType) span total offsets hindex
    omega
  unfold Binary.bytesAt
  rw [← hlo, ← hhi]
  exact KBytes.toByteArray_eq_iff.mpr (KBytes.slice_congr inputWf input'Wf content hslice)

private theorem offsetsWire_congr {array : PrimitiveArray} {start : Nat}
    (variableType : Binary.variableWidth array.type = true)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (wire : Binary.OffsetsWire input array start) :
    Binary.OffsetsWire input' array start := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← offsetAt_congr (input := input) (input' := input') inputWf input'Wf content
      variableType span total (show 0 ≤ array.length by omega)]
    exact wire.first
  · intro i hi
    rw [← offsetAt_congr (input := input) (input' := input') inputWf input'Wf content
      variableType span total hi]
    exact wire.signed i hi
  · intro i hi
    rw [← offsetAt_congr (input := input) (input' := input') inputWf input'Wf content
      variableType span total (show i ≤ array.length by omega)]
    rw [← offsetAt_congr (input := input) (input' := input') inputWf input'Wf content
      variableType span total (show i + 1 ≤ array.length by omega)]
    exact wire.monotone i hi

private theorem textWire_congr {array : PrimitiveArray} {start : Nat}
    (variableType : Binary.variableWidth array.type = true)
    (span : start + array.totalBytes ≤ input.len)
    (total : array.totalBytes = Plain.totalBytesOf input array start)
    (offsets : Binary.OffsetsWire input array start)
    (wire : Binary.TextWire input array start) :
    Binary.TextWire input' array start := by
  intro textual i hi valid
  have sameValid := validAt_congr (input := input) (input' := input') inputWf input'Wf content
    (span := by simpa [total] using span) hi
  have validInput : Plain.validAt input array start i = true := by
    rw [← sameValid] at valid
    exact valid
  specialize wire textual i hi validInput
  simpa [bytesAt_congr (input := input) (input' := input') inputWf input'Wf content
    variableType span total offsets hi] using wire

/-- A variable-width column witness transports across well-formed
content-equivalent `KBytes`, keeping exactly the same byte-cell witness. -/
theorem columnWire_congr_of_equiv {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option ByteArray)}
    (span : start + column.values.totalBytes ≤ input.len)
    (wire : Binary.ColumnWire input numRows start column cells) :
    Binary.ColumnWire input' numRows start column cells := by
  refine ⟨wire.variableType, wire.encoding, wire.length, wire.offset, wire.aligned, ?_, ?_, ?_, ?_, ?_⟩
  · rw [totalBytesOf_congr (input := input) (input' := input') inputWf input'Wf content
      wire.variableType span wire.totalBytes]
    exact wire.totalBytes
  · exact offsetsWire_congr (input := input) (input' := input') inputWf input'Wf content
      wire.variableType span wire.totalBytes wire.offsets
  · exact textWire_congr (input := input) (input' := input') inputWf input'Wf content
      wire.variableType span wire.totalBytes wire.offsets wire.text
  · rw [wire.nullCount]
    apply congrArg
    apply List.filter_congr
    intro i hi
    exact congrArg (fun b => !b) <| validAt_congr (input := input) (input' := input')
      inputWf input'Wf content
      (span := by
        rw [wire.totalBytes] at span
        exact span)
      (hindex := by
        rw [wire.length]
        exact List.mem_range.mp hi)
  · rw [wire.cells]
    refine List.map_congr_left ?_
    intro i hi
    have hvalid := validAt_congr (input := input) (input' := input') inputWf input'Wf content
      (span := by
        rw [wire.totalBytes] at span
        exact span)
      (hindex := by
        rw [wire.length]
        exact List.mem_range.mp hi)
    simp [Binary.cellAt, hvalid,
      bytesAt_congr (input := input) (input' := input') inputWf input'Wf content
        wire.variableType span wire.totalBytes wire.offsets
        (by
          rw [wire.length]
          exact List.mem_range.mp hi)]

end

end Silmaril.Proofs.Formats.Feather.V1.BinaryCongr
