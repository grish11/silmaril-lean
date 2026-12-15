module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Thms
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Examples

/-! Unchanged Parquet writer input reaches native EOS with a duplicate.
The logical target refuses it. Synthetic observations exercise admission. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Examples

open MapFile.V2Plain.Examples (bytes limits)
open MapPage.V2Plain.Examples (items pairs)

theorem native_duplicate : ¬ Admitted [items] ∧ lookup Int32.minValue pairs = some none :=
  ⟨by decide +kernel, MapPage.V2Plain.Examples.lookup_original.1⟩

theorem original : read .compatible limits (bytes false) = .error .duplicate := by
  rw [project MapFile.V2Plain.Examples.original, finish, dite_eq_right native_duplicate.1]

theorem strict : read .strict limits (bytes false) = .error (.opening .shape) :=
  open_error MapFile.V2Plain.Examples.strict

theorem short_slots : read .compatible { limits with maxSlots := 13 } (bytes false) =
    .error (.opening .budget) :=
  open_error (MapFile.V2Plain.Examples.budget 1 5 13 (by decide))

theorem swapped : read .compatible limits (bytes true) = .error (.reading (.group 0 (.pair .alignment)) []) :=
  source_error MapFile.V2Plain.Examples.swapped

/-- Synthetic termination after a duplicate-bearing native group. -/
theorem precedence (e : Failure) :
    finish "m" [items] (.readError e) = .error (.reading e [items]) := rfl

/-- Synthetic rows. Keys may repeat across maps and need not be sorted. -/
def distinctPairs : List Entry := [(Int32.maxValue, none), (Int32.minValue, some Int32.maxValue)]
def parts : Groups := [[], [none, some [], some distinctPairs, some [(Int32.maxValue, some 0)]]]

theorem admitted : Admitted parts := by decide +kernel

theorem unsorted : Exact (finish "m" parts .eos) "m" parts admitted := by
  rw [finish, dite_eq_left admitted]
  exact ⟨rfl, rfl⟩

theorem null_and_missing :
    find Int32.maxValue distinctPairs = some none ∧ find 0 distinctPairs = none := by decide +kernel

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Examples
