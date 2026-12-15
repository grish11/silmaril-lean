module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.ExampleBytes
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Thms
import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Footer
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples (limits schema batch chunk)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Examples

private theorem ordered : GroupWire limits source schema rg batch := by
  refine ⟨rfl, by decide, ?_⟩
  intro i
  have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  refine ⟨chunk, by rw [zero]; rfl, rfl, rfl, by decide, by simp [chunk], rfl, rfl,
    by decide, by decide, by decide, ?_⟩
  obtain ⟨chain, page, _⟩ := DeltaPage.V2Packed.Examples.original tail 0
  exact ⟨_, [DeltaPage.V2Packed.Examples.slots], chain, .cons ⟨page, by decide⟩ .nil, rfl⟩

private def changed : File limits where
  bytes := source
  footer := ⟨52, 109⟩
  metadata := metadata
  framed := by constructor <;> decide +kernel
  wire := by rw [show Footer.footerLength source = 57 by decide +kernel]; exact fileWire
  valid := by
    have v := V2Int64.Fixture.valid
    refine ⟨v.version, v.depthFits, v.schema, rfl, ?_⟩
    intro g hg
    cases List.mem_singleton.mp hg
    exact v.groups Examples.rg (List.mem_singleton_self _)
  schema := schema
  leaves := V2Int64.Fixture.file.leaves
  groups := [batch]
  ordered := .cons ordered .nil

public theorem original :
    Layout.check limits schema Examples.source = true ∧
    (∃ f : File limits, f.bytes = Examples.source ∧ f.LocalLayout) ∧
    readAll limits schema Examples.source = .ok ⟨schema, ⟨[batch], .eos⟩⟩ := by
  let f := V2Int64.Fixture.file
  have ok : Layout.check limits f.schema f.bytes = true := by
    rw [f.check_footer]
    change Layout.footerOK schema 52 [Examples.rg] = true
    decide +kernel
  obtain ⟨accounted, events, _⟩ := f.layout_eos ok
  exact ⟨ok, ⟨f, rfl, accounted⟩, events⟩

public theorem wrong_total :
    source.toList = Examples.source.toList.set 106 94 ∧
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ ¬ f.LocalLayout) ∧
    Layout.check limits schema source = false ∧
    readAll limits schema source = .ok ⟨schema, ⟨[batch], .eos⟩⟩ := by
  have no : Layout.check limits changed.schema changed.bytes = false := by
    rw [changed.check_footer]
    change Layout.footerOK schema 52 [rg] = false
    decide +kernel
  exact ⟨by decide +kernel, ⟨changed, rfl, rfl, by rw [← changed.layout_iff, no]; decide⟩,
    no, changed.readAll_eos.1⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Fixture
