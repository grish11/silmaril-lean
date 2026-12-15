module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Thms
public import Silmaril.Formats.Parquet.ListFile.V2Plain.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Fixture

/-! Independent admission of the complete writer file at its exact limits. -/

public section

namespace Silmaril.Formats.Parquet.ListFile.V2Plain.Examples

theorem witness : ∃ f : File limits .compatible, f.bytes = bytes ∧ f.metadata = metadata ∧
    f.names = names ∧ f.parts = [[page]] ∧ f.toOrigin.admitted :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Fixture.witness

theorem original : Observes .compatible limits bytes "xs" [[page]] .eos := by
  obtain ⟨f, b, _, n, p, fit⟩ := witness
  simpa only [b, n, p, names] using eos f fit

theorem strict : readAll .strict limits bytes = .error .shape := by
  obtain ⟨f, b, _, n, _, fit⟩ := witness
  rw [← b]
  exact strict_refusal f.toOrigin fit.1 (by rw [n]; rfl)

/-- Synthetic limits on the original footer. -/
theorem budget (groups rows slots : Nat) (short : groups < 1 ∨ rows < 5 ∨ slots < 7) :
    readAll .compatible ⟨limits.file, groups, rows, slots⟩ bytes = .error .budget :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Fixture.budget groups rows slots short

/-- Synthetic page limit. The group fails after opening and returns no batch. -/
theorem short_body :
    Observes .compatible {limits with file.page.maxBodyBytes := 16} bytes "xs" []
      (.readError (.group 0 (.page 0 4 (.checksum .byteLimit)))) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Fixture.short_body

end Silmaril.Formats.Parquet.ListFile.V2Plain.Examples
