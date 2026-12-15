module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.ExampleBytes
import Silmaril.Formats.Parquet.ListFile.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.FooterFixture

namespace Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Fixture

open Silmaril.Formats Parquet ListFile.V2Plain ListFile.V2Plain.Examples

private theorem localChunk : Local names 45 rg chunk ⟨4, 45⟩ :=
  ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def origin (l : Limits) (snap : l.file.snapshot = limits.file.snapshot) : Origin l .compatible where
  bytes := bytes
  footer := ⟨45, 217⟩
  metadata := metadata
  names := names
  root := by simp
  framed := by rw [snap]; exact framed
  wire := by rw [snap]; exact fileWire
  version := .inr rfl
  depth := by rw [snap]; decide
  rows := rfl
  groups := by
    intro g mem
    have equal : g = rg := List.mem_singleton.mp mem
    subst g
    exact ⟨_, _, localChunk⟩

private theorem group : (origin limits rfl).Group rg [page] := by
  obtain ⟨_, header, body⟩ := ListPage.V2Plain.Examples.witness tailBytes
  have h : FrameRows limits.file bytes ⟨4, 45⟩ 4 page :=
    ⟨header, rfl, by decide, by simp [page, ListPage.V2Plain.Examples.frame], rfl, rfl, _, rfl, rfl, body⟩
  exact ⟨_, _, localChunk, .cons h (.nil 45), by decide, rfl, rfl⟩

public theorem witness : ∃ f : File limits .compatible, f.bytes = bytes ∧ f.metadata = metadata ∧
    f.names = names ∧ f.parts = [[page]] ∧ f.toOrigin.admitted := by
  let f : File limits .compatible := ⟨origin limits rfl, [[page]], .cons group .nil⟩
  exact ⟨f, rfl, rfl, rfl, rfl, show bytes.length ≤ 225 by rw [size],
    show Fits limits [rg] by decide⟩

public theorem budget (groups rows slots : Nat) (short : groups < 1 ∨ rows < 5 ∨ slots < 7) :
    readAll .compatible ⟨limits.file, groups, rows, slots⟩ bytes = .error .budget := by
  let o := origin ⟨limits.file, groups, rows, slots⟩ rfl
  apply short_budget o (show bytes.length ≤ 225 by rw [size])
  change ¬ (1 ≤ groups ∧ 5 ≤ rows ∧ 7 ≤ slots)
  omega

public theorem short_body :
    Observes .compatible {limits with file.page.maxBodyBytes := 16} bytes "xs" []
      (.readError (.group 0 (.page 0 4 (.checksum .byteLimit)))) := by
  let o := origin {limits with file.page.maxBodyBytes := 16} rfl
  have fit : o.admitted := ⟨show bytes.length ≤ 225 by rw [size], show Fits limits [rg] by decide⟩
  have bad := page_error o localChunk (.nil 4) (by decide) (by decide)
    (ListPage.V2Plain.Examples.short_body tailBytes)
  exact (prefix_error o fit (before := []) (after := []) rfl .nil bad).2

end Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Fixture
