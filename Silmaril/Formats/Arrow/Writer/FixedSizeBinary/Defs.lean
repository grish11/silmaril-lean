module

public import Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Defs
public import Silmaril.Formats.Bytes

/-! Two fixed-size primitive buffers for a single opaque column. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Writer.FixedSizeBinary

open MetadataWriter.FixedSizeBinarySchema (Declaration WidthOK)

abbrev Slot := Option Bytes

def Fits (field : Declaration) : Slot → Prop
  | none => field.nullable = true
  | some bytes => bytes.length = field.width

instance (field : Declaration) (x : Slot) : Decidable (Fits field x) := by
  cases x <;> unfold Fits <;> infer_instance

/-- Zero filling is a canonical writer choice. A cleared validity bit
masks the entire physical slot, regardless of its contents. -/
def physical (width : Nat) : Slot → List UInt8
  | none => List.replicate width 0
  | some bytes => bytes.toList

def values (width : Nat) (xs : List Slot) : KBytes :=
  emitWords 1 ((xs.flatMap (physical width)).map UInt8.toNat)

/-- Always emit an explicit validity bitmap, including for all-present
columns. There is no offset buffer. -/
def pieces (width : Nat) (xs : List Slot) : List KBytes :=
  [emitBitmap xs, values width xs]

def bodySize (width rows : Nat) : Nat :=
  let bitmap := (rows + 7) / 8
  let data := width * rows
  bitmap + padding bitmap + (data + padding data)

/-- These limits apply to one column. They do not bound a whole record
or the aggregate serialized stream. -/
def Admitted (l : Limits) (field : Declaration) (xs : List Slot) : Prop :=
  WidthOK field.width ∧ xs.length ≤ l.rows ∧ xs.length < 2^63 ∧
    bodySize field.width xs.length ≤ l.bodyBytes ∧ bodySize field.width xs.length < 2^63 ∧
    ∀ x ∈ xs, Fits field x

instance (l : Limits) (field : Declaration) (xs : List Slot) : Decidable (Admitted l field xs) := by
  unfold Admitted
  infer_instance

/-- Check shape and padded extent before constructing the two buffers. -/
def emit (l : Limits) (field : Declaration) (xs : List Slot) : Option (List KBytes) :=
  if Admitted l field xs then some (pieces field.width xs) else none

/-- Read one slot. An empty validity buffer means all present. Missing
physical bytes are an error even when the corresponding bit is clear.
The outer option denotes failure. The inner option denotes validity. -/
def readSlot (field : Declaration) (bitmap data : KBytes) (i : Nat) : Option Slot := do
  if ¬ WidthOK field.width ∨ !bitmap.wf ∨ !data.wf ∨ field.width * i + field.width > data.len then none
  else if ← Body.validAt bitmap i then
    some (some (.ofList (data.slice (field.width * i) field.width).toList))
  else if field.nullable then some none else none

end Silmaril.Formats.Arrow.Writer.FixedSizeBinary
