module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Defs
public import Silmaril.Formats.Arrow.DateBatch.Defs

/-! Delimited uncompressed RecordBatch for one nullable DATE64 field.
The [fixed-width layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L351-L370)
retains a physical word at null positions. Only present values must
denote whole days on the uniform Unix millisecond scale. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64

open Arrow
open Silmaril.Numeric.Gregorian (CivilDate)

abbrev Millis := List (Option Int64)

def record (xs : Millis) (bitmap data : Buffer) : RecordBatch :=
  ⟨xs.length, [⟨xs.length, xs.countP Option.isNone⟩], [bitmap, data]⟩

/-- Each physical slot contains eight little-endian bytes. The validity
bit selects whether their signed interpretation is observable. -/
def Slot (bitmap data : KBytes) (i : Nat) (x : Option Int64) : Prop :=
  ∃ valid word, Body.validAt bitmap i = some valid ∧ data.readLE (8 * i) 8 = some word ∧
    x = if valid then some (Int64.ofNat word) else none

/-- Original metadata, descriptors, bitmap and signed words. Even a
physically well-formed record can contain a fractional day. -/
structure RecordAt (limits : Limits) (msg body : KBytes) (xs : Millis) where
  bitmap : Buffer
  data : Buffer
  metadata : Metadata.BatchAt limits msg (record xs bitmap data) body.len
  source : body.wf = true
  aligned : body.len % 8 = 0
  size : body.len ≤ limits.bodyBytes
  ordered : BuffersFit body.len 0 [bitmap, data]
  bits : bitmap.length = 0 ∨ xs.length ≤ 8 * bitmap.length
  words : 8 * xs.length ≤ data.length
  slots : List.Forall₂ (Slot (Body.sliceBuffer body bitmap) (Body.sliceBuffer body data))
    (List.range xs.length) xs

/-- Schema.fbs imposes exact divisibility by 86,400,000 on present
values. Bits hidden under a null have no divisibility obligation. -/
def WholeDays (xs : Millis) : Prop :=
  ∀ x, some x ∈ xs → x.toInt % DateInterop.Date64.millisecondsPerDay = 0

/-- A date is determined by the exact signed quotient since 1970-01-01. -/
inductive CivilSlot : Option Int64 → Option CivilDate → Prop where
  | null : CivilSlot none none
  | value (x : Int64) (whole : x.toInt % DateInterop.Date64.millisecondsPerDay = 0) :
      CivilSlot (some x) (some (CivilDate.ofEpochDay (x.toInt / DateInterop.Date64.millisecondsPerDay)))

end Silmaril.Formats.Feather.V2.Temporal.Date64
