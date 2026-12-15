module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.ExampleBytes
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Thms
import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Footer
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples

private theorem ordered : GroupWire limits source schema rg batch := by
  refine ⟨rfl, by decide, ?_⟩
  intro i
  have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  refine ⟨chunk, by rw [zero]; rfl, rfl, rfl, by decide, by simp [chunk], rfl, rfl,
    by decide, by decide, by decide, ?_⟩
  obtain ⟨chain, page, _⟩ := DeltaPage.V2Packed.Examples.original tail 0
  exact ⟨_, [DeltaPage.V2Packed.Examples.slots], chain, .cons ⟨page, by decide⟩ .nil, rfl⟩

private theorem valid : Footer.FlatTypedValid (fun _ => .int64) 52 32 metadata where
  version := .inr rfl
  depthFits := by decide
  schema := by
    refine ⟨_, _, rfl, rfl, rfl, .inl rfl, rfl, by decide, by decide, ?_⟩
    simp [leaf, FlatColumn.Layout.repetition]
  rows := rfl
  groups := by
    intro g mem
    cases List.mem_singleton.mp mem
    refine ⟨by decide, by decide, rfl, ?_⟩
    simp [rg, chunk, Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

private def file : File limits where
  bytes := source
  footer := ⟨52, 109⟩
  metadata := metadata
  framed := by constructor <;> decide +kernel
  wire := by rw [show Footer.footerLength source = 57 by decide +kernel]; exact fileWire
  valid := valid
  schema := schema
  leaves := by simp [metadata, schema]
  groups := [batch]
  ordered := .cons ordered .nil

public theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata) ∧
      readAll limits schema source = .ok ⟨schema, ⟨[batch], .eos⟩⟩ ∧
      (readAll limits schema source).collect = .ok ⟨⟨schema, batch.toRows⟩, .eos⟩ := by
  refine ⟨⟨file, rfl, rfl⟩, file.readAll_eos.1, ?_⟩
  simpa only [file, File.denote, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] using file.readAll_eos.2

public theorem too_few_rows :
    readAll {limits with column.maxRows := 5} schema source =
      .ok ⟨schema, ⟨[], .readError (.decode 0 (.column (.column 0 0 "n" (.rowLimit 5 6))))⟩⟩ := by
  obtain ⟨s, checked, _, _, md, bs, binds, pos, _⟩ := file.read_columns
  obtain ⟨count, found⟩ := Snapshot.check_groups checked
  rw [md] at count found
  have at_ : s.groupAt 0 = some rg := found 0
  change s.groupCount = 1 at count
  change Snapshot.check limits.snapshot source = .ok s at checked
  change bindLeaves s schema = .ok bs at binds
  let low := {limits with column.maxRows := 5}
  have bad : group (schema := schema) low bs 0 rg = .error (.column (.column 0 0 "n" (.rowLimit 5 6))) := by
    simp [group, low, schema, limits, rg, WholeFile.Ordered.sequenceFin,
      FlatColumn.readColumn, FlatColumn.readColumnFor, at_, selection, Except.mapError, bind, Except.bind]
    exact pos ⟨0, by decide⟩
  simp only [readAll, checked, binds, Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, count, Reader.denoteGroups, Snapshot.Checked.readGroup, at_, ← show
    low = {limits with column.maxRows := 5} from rfl, bad]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture
