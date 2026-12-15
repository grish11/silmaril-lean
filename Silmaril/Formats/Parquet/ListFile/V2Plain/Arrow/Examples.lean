module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Arrow.Thms
public import Silmaril.Formats.Parquet.ListFile.V2Plain.Examples

/-! Reuse the unchanged 225-byte PyArrow footer and page. The target
budget edits below are synthetic. No successful emission is assumed. -/

public section

namespace Silmaril.Formats.Parquet.ListFile.V2Plain.ToArrow.Examples

open V2Plain.Examples (bytes limits)

theorem original : Exact (read .compatible limits bytes) "xs" [ListPage.V2Plain.Examples.rows] .eos :=
  project V2Plain.Examples.original

theorem nested :
    (Arrow.RecursiveSchema.Stream.Events.eraseBatch (batch "xs" ListPage.V2Plain.Examples.rows)).rows =
      [[none], [some (.list [])], [some (.list [none])],
        [some (.list [some (.int32 Int32.minValue), none, some (.int32 Int32.maxValue)])],
        [some (.list [some (.int32 0)])]] := by
  rw [erase_batch]
  rfl

theorem strict (ipc : Arrow.RecursiveSchema.Batch.Limits) :
    convert .strict limits ipc bytes = .error (.openError .shape) :=
  (open_error ipc V2Plain.Examples.strict).2

theorem short_target (ipc : Arrow.RecursiveSchema.Batch.Limits) (empty : ipc.schema.ipc.batches = 0) :
    convert .compatible limits ipc bytes = .error (.writer (.batchLimit 1 0)) := by
  obtain ⟨f, b, m, _, _, fit⟩ := V2Plain.Examples.witness
  have refused := short_batches ipc f fit (by rw [empty, m]; decide)
  simpa only [b, m, empty, V2Plain.Examples.metadata, List.length_singleton] using refused

theorem short_source (ipc : Arrow.RecursiveSchema.Batch.Limits) :
    convert .compatible {limits with file.page.maxBodyBytes := 16} ipc bytes =
      .error (.readError (.group 0 (.page 0 4 (.checksum .byteLimit))) []) :=
  (source_error ipc V2Plain.Examples.short_body).2

end Silmaril.Formats.Parquet.ListFile.V2Plain.ToArrow.Examples
