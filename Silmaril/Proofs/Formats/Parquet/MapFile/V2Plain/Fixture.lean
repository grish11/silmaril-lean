module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.ExampleBytes
import Silmaril.Formats.Parquet.MapFile.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.FooterFixture

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Fixture

open Silmaril.Formats Parquet MapFile.V2Plain MapFile.V2Plain.Examples

open MapPage.V2Plain (Chunk)
open MapPage.V2Plain.Examples (items)

private theorem localPair : Local names 90 rg binding :=
  ⟨rfl, by decide, by decide, ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩,
    ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩⟩

private def origin (swap : Bool) (l : Limits) (snap : l.file.snapshot = limits.file.snapshot) : Origin l .compatible where
  bytes := bytes swap
  footer := ⟨90, 340⟩
  metadata := metadata
  names := names
  root := by simp
  framed := by rw [snap]; exact framed swap
  wire := by rw [snap]; exact fileWire swap
  version := .inr rfl
  depth := by rw [snap]; decide
  rows := rfl
  groups := by
    intro g mem
    have equal : g = rg := List.mem_singleton.mp mem
    subst g
    exact ⟨_, localPair⟩

/-- Both siblings use the same limits. Only the example value body cap grows. -/
private theorem larger {src : Bytes} {ps : MapPage.V2Plain.Pages}
    (w : Chunk .value src MapPage.V2Plain.Examples.value ps) :
    Chunk .value src (leaf limits.file binding.values) ps := by
  have lift {pos xs} (chain : MapPage.V2Plain.Chain .value src MapPage.V2Plain.Examples.value pos xs) :
      MapPage.V2Plain.Chain .value src (leaf limits.file binding.values) pos xs := by
    induction chain with
    | done => exact .done
    | page frame _ ih =>
      obtain ⟨i, kind, plain, body⟩ := frame.body
      exact .page ⟨frame.wire, frame.sizes, Nat.le_trans frame.cap (by decide), frame.crc,
        frame.status, frame.events, i, kind, plain,
        ⟨body.rowCap, body.rowCount, body.slotCount, body.nullCount, body.sections⟩⟩ ih
  exact ⟨w.positive, w.inside, lift w.chain, w.cap⟩

private theorem group : (origin false limits rfl).Group rg items := by
  obtain ⟨ks, vs, k, v, left, right⟩ := MapPage.V2Plain.Examples.witness false tailBytes
  refine ⟨binding, ks, vs, localPair, k, larger v, left, right, rfl, ?_, ?_⟩
  · rw [(MapPage.V2Plain.chunk k).2.1, left]; rfl
  · rw [(MapPage.V2Plain.chunk v).2.1, right]; rfl

public theorem witness : ∃ f : File limits .compatible, f.bytes = bytes false ∧ f.metadata = metadata ∧
    f.names = names ∧ f.parts = [items] ∧ f.toOrigin.admitted := by
  let f : File limits .compatible := ⟨origin false limits rfl, [items], .cons group .nil⟩
  exact ⟨f, rfl, rfl, rfl, rfl, show (bytes false).length ≤ 348 by rw [size],
    show Fits limits [rg] by decide⟩

public theorem budget (groups rows slots : Nat) (short : groups < 1 ∨ rows < 5 ∨ slots < 14) :
    readAll .compatible ⟨limits.file, groups, rows, slots⟩ (bytes false) = .error .budget := by
  let o := origin false ⟨limits.file, groups, rows, slots⟩ rfl
  apply short_budget o (show (bytes false).length ≤ 348 by rw [size])
  change ¬ (1 ≤ groups ∧ 5 ≤ rows ∧ 14 ≤ slots)
  omega

public theorem swapped :
    Observes .compatible limits (bytes true) "m" [] (.readError (.group 0 (.pair .alignment))) := by
  let o := origin true limits rfl
  have fit : o.admitted := ⟨show (bytes true).length ≤ 348 by rw [size], show Fits limits [rg] by decide⟩
  obtain ⟨ks, vs, k, v, left, right⟩ := MapPage.V2Plain.Examples.witness true tailBytes
  have bad := alignment_error o localPair k (larger v) (by rw [left, right]; decide)
  exact (prefix_error o fit (before := []) (after := []) rfl .nil bad).2

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Fixture
