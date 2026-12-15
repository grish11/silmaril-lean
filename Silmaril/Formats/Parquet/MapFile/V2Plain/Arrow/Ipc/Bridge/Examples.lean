module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Bridge.Thms
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Examples

/-! Original duplicate-bearing Parquet file, synthetic limits and
the typed rows of the distinct-key writer example. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge.Examples

open MapFile.V2Plain.Examples (limits bytes)
open MapPage.V2Plain.Examples (items)

variable (t : Caps) (n : Nat)

theorem original : convert .compatible limits t n (bytes false) = .error (.input .duplicate) :=
  input_error ToArrow.Examples.original

theorem strict : convert .strict limits t n (bytes false) = .error (.input (.opening .shape)) :=
  input_error ToArrow.Examples.strict

theorem short_source : convert .compatible {limits with maxSlots := 13} t n (bytes false) =
    .error (.input (.opening .budget)) :=
  input_error ToArrow.Examples.short_slots

theorem swapped : convert .compatible limits t n (bytes true) =
    .error (.input (.reading (.group 0 (.pair .alignment)) [])) :=
  input_error ToArrow.Examples.swapped

/-- Synthetic termination after a completed group that contains duplicate keys. -/
theorem precedence (e : Fault) :
    encode t n (finish "m" [items] (.readError (.group 1 e))) =
      .error (.input (.reading (.group 1 e) [items])) := rfl

def rows : List Row :=
  [none, some [], some [(1, none)],
    some [(Int32.minValue, some Int32.maxValue), (0, none), (-2147483647, none)],
    some [(Int32.maxValue, some Int32.minValue)]]

def caps : Caps := ⟨⟨⟨320, 88, 4, 5, 1⟩, 5, 5⟩, 712⟩

theorem unique : Admitted [rows] := by decide +kernel

theorem fits : StreamWriter.Fits caps 5 "m" [rows] := by
  unfold StreamWriter.Fits StreamWriter.Totals SchemaWriter.Fits StreamWriter.PerRecord RecordWriter.Fits BodyWriter.Fits
  decide +kernel

theorem exact_target :
    encode caps 5 (events "m" [rows] unique) = .ok (StreamWriter.bytes "m" [rows]) ∧
      Ipc.read caps (StreamWriter.bytes "m" [rows]) = .ok ⟨"m", [rows], unique⟩ := by
  rw [encode_events, (StreamWriter.readback fits).1]
  exact ⟨rfl, (StreamWriter.typed fits unique).1⟩

theorem short_bytes :
    encode {caps with maxBytes := 711} 5 (events "m" [rows] unique) =
      .error (.target (.schema .byteLimit)) := by rw [encode_events]; rfl

theorem short_entries :
    encode {caps with record.totalChildren := 4} 5 (events "m" [rows] unique) =
      .error (.target .entryLimit) ∧
    encode caps 4 (events "m" [rows] unique) =
      .error (.target (.record 0 (.body .entryLimit))) := by
  rw [encode_events, encode_events]
  exact ⟨rfl, rfl⟩

theorem charges : 2 * leafSlots rows = 14 ∧ StreamWriter.entryCount [rows] = 5 ∧
    StreamWriter.byteSize "m" [rows] = 712 ∧ StreamWriter.byteSize "m" [] = 336 ∧
    StreamWriter.byteSize "m" [[]] = 632 := by decide +kernel

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge.Examples
