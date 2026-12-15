module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Thms
public import Silmaril.Formats.Parquet.MapFile.V2Plain.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Fixture

/-! Independent admission of the complete writer file at its exact limits. -/

public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.Examples

open MapPage.V2Plain.Examples (items)

theorem witness : ∃ f : File limits .compatible, f.bytes = bytes false ∧ f.metadata = metadata ∧
    f.names = names ∧ f.parts = [items] ∧ f.toOrigin.admitted :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Fixture.witness

theorem original : Observes .compatible limits (bytes false) "m" [items] .eos := by
  obtain ⟨f, b, _, n, p, fit⟩ := witness
  simpa only [b, n, p, names] using eos f fit

theorem strict : readAll .strict limits (bytes false) = .error .shape := by
  obtain ⟨f, b, _, n, _, fit⟩ := witness
  rw [← b]
  exact strict_refusal f.toOrigin fit.1 (by rw [n]; rfl)

/-- Synthetic limits on the original footer. -/
theorem budget (groups rows slots : Nat) (short : groups < 1 ∨ rows < 5 ∨ slots < 14) :
    readAll .compatible ⟨limits.file, groups, rows, slots⟩ (bytes false) = .error .budget :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Fixture.budget groups rows slots short

/-- Synthetic exchange of null and empty on only the value side. -/
theorem swapped :
    Observes .compatible limits (bytes true) "m" [] (.readError (.group 0 (.pair .alignment))) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Fixture.swapped

end Silmaril.Formats.Parquet.MapFile.V2Plain.Examples
