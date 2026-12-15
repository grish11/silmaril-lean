module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.ExampleBytes
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Footer
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples (limits schema batch chunk)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples

private theorem ordered : GroupWire limits source schema rg batch := by
  refine ⟨rfl, by decide, ?_⟩
  intro i
  have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  refine ⟨chunk, by rw [zero]; rfl, rfl, rfl, by decide, by simp [chunk], rfl, rfl,
    by decide, by decide, by decide, ?_⟩
  obtain ⟨chain, page, _⟩ := DeltaPage.V2Packed.Examples.original tail 0
  exact ⟨_, [DeltaPage.V2Packed.Examples.slots], chain, .cons ⟨page, by decide⟩ .nil, rfl⟩

set_option maxRecDepth 4096 in
private def writer : Compatible.File limits where
  bytes := source
  footer := ⟨52, 174⟩
  metadata := metadata
  framed := by constructor <;> decide +kernel
  wire := by rw [show Footer.footerLength source = 122 by decide +kernel]; exact fileWire
  valid := by
    have v := V2Int64.Fixture.valid
    refine ⟨v.version, v.depthFits, ?_, rfl, ?_⟩
    · obtain ⟨_, ls, eq, _, _, _, _, pos, names, typed⟩ := v.schema
      have same := congrArg List.tail eq
      change [leaf ("n", .optional)] = ls at same
      subst ls
      exact ⟨root, _, rfl, rfl, rfl, .inr rfl, rfl, pos, names, typed⟩
    · intro g hg
      cases List.mem_singleton.mp hg
      exact v.groups Examples.rg (List.mem_singleton_self _)
  schema := schema
  leaves := V2Int64.Fixture.file.leaves
  groups := [batch]
  ordered := .cons ordered .nil

public theorem original :
    (∃ f : Compatible.File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.LocalLayout) ∧
    Layout.check limits schema source = true ∧
    readAll limits schema source = .ok ⟨schema, ⟨[batch], .eos⟩⟩ := by
  have ok : Layout.check limits writer.schema writer.bytes = true := by
    rw [writer.check_footer]
    change Layout.footerOK schema 52 [rg] = true
    decide +kernel
  obtain ⟨layout, events, _⟩ := writer.layout_eos ok
  exact ⟨⟨writer, rfl, rfl, layout⟩, ok, events⟩

public theorem omitted :
    ∃ f : Compatible.File limits, f.bytes = Examples.source ∧ f.metadata = Examples.metadata ∧
      f.LocalLayout ∧ readAll limits schema f.bytes = .ok ⟨schema, ⟨[batch], .eos⟩⟩ := by
  let f := Compatible.ofStrict V2Int64.Fixture.file
  have ok : Layout.check limits f.schema f.bytes = true := by
    rw [f.check_footer]
    change Layout.footerOK schema 52 [Examples.rg] = true
    decide +kernel
  exact ⟨f, rfl, rfl, (f.layout_eos ok).1, f.readAll_eos.1⟩

public theorem outside_strict (f : File limits) : f.bytes ≠ source := by
  intro same
  obtain ⟨s, opened, _, _, md, _⟩ := f.read_columns
  obtain ⟨t, read, _, _, record, _⟩ := writer.read_columns
  rw [same] at opened
  cases Except.ok.inj (opened.symm.trans read)
  have first : f.metadata.schema.head? = some root := by rw [← md, record]; rfl
  cases Footer.Wire.Compatible.strict_root f.wire first rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture
