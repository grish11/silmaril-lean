module

public import Silmaril.Formats.Feather.V1.Canonical.Defs
public import Silmaril.Formats.Feather.V1.Int32.Examples
public import Silmaril.Formats.Feather.V1.Plain.Examples
public import Silmaril.Formats.Feather.V1.Category.Examples
public import Silmaril.Formats.Feather.V1.Category.WidthsExamples
public import Silmaril.Formats.Feather.V1.Category.ExplicitNoneExamples
public import Silmaril.Formats.Feather.V1.Fixed.Examples
public import Silmaril.Formats.Feather.V1.Fixed.BoolFloatExamples
public import Silmaril.Formats.Feather.V1.Binary.Examples
public import Silmaril.Formats.Feather.V1.Binary.LargeExamples
public import Silmaril.Formats.Feather.V1.Physical.Examples
public import Silmaril.Formats.Feather.V1.Physical.CategoryExamples
public import Silmaril.Formats.Feather.V1.Physical.TemporalExamples
import Silmaril.Formats.Feather.V1.Canonical.Thms
import Silmaril.Formats.Feather.V1.Category.Thms
import Silmaril.Formats.Feather.V1.Physical.Temporal.Thms
import Silmaril.Formats.Feather.V1.Physical.Thms
public import Silmaril.Formats.TimeSeriesTimestamp.Defs

@[expose] public section

/-! Every pinned Feather V1 fixture whose columns `V1.Physical` admits is in
the canonical-writer refinement: its buffer padding is zero. The fixtures were
written by PyArrow 26.0.1, except `explicit-none.feather`, whose data bytes
come from `two-int32.feather`.

One-byte mutations of `mixed.feather` set a padding byte. The physical relation
still holds with the same columns, and the canonical check rejects the file. -/

namespace Silmaril.Formats.Feather.V1.Canonical.Examples

open Silmaril Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def accepts : Except ProfileError (List Physical.PhysicalColumn) → Bool
  | .ok _ => true
  | .error _ => false

theorem twoInt32 : accepts (readFile Int32.Examples.fixtureFraming) = true := by
  decide +kernel

theorem nullable : accepts (readFile Plain.Examples.fixtureFraming) = true := by
  decide +kernel

theorem category : accepts (readFile Category.Examples.fixtureFraming) = true := by
  decide +kernel

theorem categoryWidths :
    accepts (readFile Category.WidthsExamples.fixtureFraming) = true := by
  decide +kernel

theorem explicitNone :
    accepts (readFile Category.ExplicitNoneExamples.fixtureFraming) = true := by
  decide +kernel

theorem fixedWidth : accepts (readFile Fixed.Examples.fixtureFraming) = true := by
  decide +kernel

theorem boolFloat : accepts (readFile Fixed.BoolFloatExamples.fixtureFraming) = true := by
  decide +kernel

theorem binary : accepts (readFile Binary.Examples.fixtureFraming) = true := by
  decide +kernel

theorem largeUtf8 :
    accepts (readFile Binary.LargeExamples.largeUtf8Framing) = true := by
  decide +kernel

theorem largeBinary :
    accepts (readFile Binary.LargeExamples.largeBinaryFraming) = true := by
  decide +kernel

theorem mixed : accepts (readFile Physical.Examples.fixtureFraming) = true := by
  decide +kernel

theorem mixedCategory :
    accepts (readFile Physical.CategoryExamples.fixtureFraming) = true := by
  decide +kernel

section

open Silmaril.Formats.Feather.V1.Physical.TemporalExamples (fixture fixtureFraming expected)

/-- Independently specified spans for the existing mixed temporal fixture. -/
def temporalTable : Table := ⟨"", 3, [
  ⟨"at", .mk .int64 .plain 8 3 1 32, ""⟩,
  ⟨"naive", .mk .int64 .plain 40 3 1 32, ""⟩,
  ⟨"day", .mk .int32 .plain 72 3 1 24, ""⟩,
  ⟨"clock", .mk .int32 .plain 96 3 1 24, ""⟩,
  ⟨"note", .mk .largeUtf8 .plain 120 3 1 48, ""⟩], 2, ""⟩

private theorem ok_of_toOption {α ε : Type} {result : Except ε α} {wanted : α}
    (h : result.toOption = some wanted) : result = .ok wanted := by
  cases result <;> simp_all [Except.toOption]

private theorem temporal_layout :
    Physical.ColumnsWire fixture 3 8 temporalTable.columns
      (expected.map Physical.PhysicalColumn.cells) 168 := by
  unfold temporalTable expected
  repeat' apply Physical.ColumnsWire.cons
  all_goals first
    | exact .nil _
    | refine Physical.ColumnWire.temporal rfl rfl ?_
      constructor <;> decide +kernel
    | apply Physical.ColumnWire.variable
      constructor <;> try decide +kernel
      · constructor <;> decide +kernel
      · unfold Binary.TextWire
        decide +kernel

/-- Bind the explicit spans and cells to the fixture by checking metadata,
header, payload layout and padding without invoking either whole-file reader. -/
theorem temporal_wire :
    Wire fixtureFraming temporalTable (expected.map Physical.PhysicalColumn.cells) expected := by
  refine wire_of_paddingChecked ?_ (by decide +kernel)
  refine ⟨?_, by decide +kernel, temporal_layout, rfl⟩
  apply Category.readMetadata_sound
  apply ok_of_toOption
  decide +kernel

/-- Both readers recover all five columns, including both timestamp zones
and the distinct null positions in the date, time and text columns. -/
theorem temporal_read :
    Physical.readFile fixtureFraming = .ok expected ∧ readFile fixtureFraming = .ok expected :=
  ⟨(Physical.readFile_ordered temporal_wire.physical).1, readFile_complete temporal_wire⟩

end

theorem temporal : accepts (readFile Physical.TemporalExamples.fixtureFraming) = true := by
  rw [temporal_read.2]
  rfl

/-- The canonical refinement preserves the same typed nullable observation of
`temporal.feather`'s first timestamp column as the mixed physical reader. -/
theorem temporal_at_observed :
    (match readFile Physical.TemporalExamples.fixtureFraming with
    | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly 0 columns
    | .error _ => .error (.missingColumn 0)) = .ok Physical.TemporalExamples.expectedAtObserved := by
  rw [temporal_read.2]
  rfl

def readsMixed : Except ProfileError (List Physical.PhysicalColumn) → Bool
  | .ok observation => decide (observation = Physical.Examples.expected)
  | .error _ => false

/-- `mixed.feather` is in the canonical relation with its exact physical
columns. -/
theorem mixed_wire :
    ∃ table cells, Wire Physical.Examples.fixtureFraming table cells
      Physical.Examples.expected := by
  have h : readsMixed (readFile Physical.Examples.fixtureFraming) = true := by
    decide +kernel
  unfold readsMixed at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

/-! ## Padding mutations of `mixed.feather` -/

/-- Replace byte `position` with `value`. -/
def patch (bytes : KBytes) (position value : Nat) : KBytes :=
  bytes.slice 0 position ++ .leaf 1 value ++
    bytes.slice (position + 1) (bytes.len - (position + 1))

def physicalReads (input : KBytes) (framing : LegacyFraming input) : Bool :=
  match Physical.readFile framing with
  | .ok observation => decide (observation = Physical.Examples.expected)
  | .error _ => false

def rejectsAt (position : Nat) : Except ProfileError (List Physical.PhysicalColumn) → Bool
  | .error (.padding found) => found == position
  | .ok _ => false
  | .error _ => false

/-- Byte 9: padding after the one-byte validity bitmap of column `n`. -/
def bitmapPad : KBytes := patch Physical.Examples.fixture 9 0xff

def bitmapPadFraming : LegacyFraming bitmapPad := Physical.Examples.frame bitmapPad (by decide)

/-- Byte 175: padding after the three data bytes of column `b` (168–170). -/
def dataPad : KBytes := patch Physical.Examples.fixture 175 0x01

def dataPadFraming : LegacyFraming dataPad := Physical.Examples.frame dataPad (by decide)

theorem bitmapPad_checked :
    physicalReads bitmapPad bitmapPadFraming = true ∧
      rejectsAt 9 (readFile bitmapPadFraming) = true := by
  decide +kernel

theorem dataPad_checked :
    physicalReads dataPad dataPadFraming = true ∧
      rejectsAt 171 (readFile dataPadFraming) = true := by
  decide +kernel

/-- The mutated file still has the original physical columns. -/
theorem bitmapPad_physical :
    ∃ table cells, Physical.Wire bitmapPadFraming table cells Physical.Examples.expected := by
  have h := bitmapPad_checked.1
  unfold physicalReads at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact Physical.readFile_sound read
  · exact absurd h Bool.false_ne_true

/-- No canonical witness exists for the bitmap-padding mutation, under any
framing of its bytes, although the physical one does (`bitmapPad_physical`). -/
theorem bitmapPad_excluded (framing : LegacyFraming bitmapPad) (table : Table)
    (cells : List Physical.Cells) (observation : List Physical.PhysicalColumn) :
    ¬ Wire framing table cells observation :=
  excluded_input (framing := bitmapPadFraming) (by decide +kernel) framing table cells
    observation

/-- No canonical witness exists for the data-padding mutation, under any
framing of its bytes. -/
theorem dataPad_excluded (framing : LegacyFraming dataPad) (table : Table)
    (cells : List Physical.Cells) (observation : List Physical.PhysicalColumn) :
    ¬ Wire framing table cells observation :=
  excluded_input (framing := dataPadFraming) (by decide +kernel) framing table cells observation

end Silmaril.Formats.Feather.V1.Canonical.Examples
