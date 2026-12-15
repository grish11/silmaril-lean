module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Defs
public import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Slots

public section

namespace Silmaril.Formats.Arrow.Writer.FixedSizeBinary

open MetadataWriter.FixedSizeBinarySchema (Declaration WidthOK)

variable {field : Declaration} {xs : List Slot}

/-- Numeric caps, width, nullability and cell lengths decide column emission. -/
theorem emit_iff {l : Limits} {ps : List KBytes} :
    emit l field xs = some ps ↔ Admitted l field xs ∧ ps = pieces field.width xs := by
  by_cases ok : Admitted l field xs <;> simp [emit, ok, eq_comm]

/-- A missing physical slot fails regardless of validity. -/
theorem short_slot {bitmap data : KBytes} {i : Nat} (short : data.len < field.width * i + field.width) :
    readSlot field bitmap data i = none := by
  simp [readSlot, short]

/-- The unpadded values buffer includes a complete slot even at a null. -/
theorem values_length (h : ∀ x ∈ xs, Fits field x) :
    (values field.width xs).len = field.width * xs.length :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.values_length h

/-- At the original index the bit records presence and the stride preserves byte order. -/
theorem slot_window (h : ∀ x ∈ xs, Fits field x) (i : Nat) (hi : i < xs.length) :
    Body.validAt (emitBitmap xs) i = some xs[i].isSome ∧
      ((values field.width xs).slice (field.width * i) field.width).toList = physical field.width xs[i] :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.slot_window h i hi

/-- The emitted buffers recover the exact typed cell or null. -/
theorem read_slot (width : WidthOK field.width) (h : ∀ x ∈ xs, Fits field x)
    (i : Nat) (hi : i < xs.length) :
    readSlot field (emitBitmap xs) (values field.width xs) i = some xs[i] :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.read_slot width h i hi

/-- Readback also applies to slices with the same bytes from a packed record body. -/
theorem read_slot_of_windows (width : WidthOK field.width) (h : ∀ x ∈ xs, Fits field x)
    {bitmap data : KBytes} (bw : bitmap.wf = true) (dw : data.wf = true)
    (bits : bitmap.toList = (emitBitmap xs).toList)
    (bytes : data.toList = (values field.width xs).toList) (i : Nat) (hi : i < xs.length) :
    readSlot field bitmap data i = some xs[i] :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.read_slot_of_windows width h bw dw bits bytes i hi

/-- No assumption about the contents of a masked physical slot is needed. -/
theorem masked (width : WidthOK field.width) (nullable : field.nullable = true)
    {bitmap data : KBytes} {i : Nat} (bw : bitmap.wf = true) (dw : data.wf = true)
    (bit : Body.validAt bitmap i = some false) (fits : field.width * i + field.width ≤ data.len) :
    readSlot field bitmap data i = some none :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.masked width nullable bw dw bit fits

/-- The two descriptors exclude padding, while the aligned body includes it. -/
theorem packed (h : ∀ x ∈ xs, Fits field x) :
    let ps := pieces field.width xs
    let ds := (packBuffers 0 ps).1
    let body := (packBuffers 0 ps).2
    let n := (xs.length + 7) / 8
    ds = [⟨0, n⟩, ⟨n + padding n, field.width * xs.length⟩] ∧
      PackedWire body.toList 0 ps ds ∧ body.wf = true ∧
      body.len = bodySize field.width xs.length ∧ body.len % 8 = 0 :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.packed h

end Silmaril.Formats.Arrow.Writer.FixedSizeBinary
