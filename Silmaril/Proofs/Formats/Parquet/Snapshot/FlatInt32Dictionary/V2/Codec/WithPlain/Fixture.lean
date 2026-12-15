module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.ExampleBytes
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Thms
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Source.Defs
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Examples
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Footer

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary.ToIpc (schema)
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Examples

private theorem ordered : GroupWire limits source 77 fields group rows := by
  obtain ⟨⟨i, j, w, decl, _, _, _, _, slots⟩, _⟩ := FlatScan.Snappy.V2.Examples.chunk tail
  intro k
  have zero : k.val = 0 := by
    have := k.isLt
    change k.val < 1 at this
    omega
  simp only [zero]
  refine ⟨chunk, .snappyPlain ⟨4, 77⟩ [i, j], rfl, ⟨w, decl⟩, ?_⟩
  simpa [rows, Chunk.slots, List.map_map, Function.comp_def] using slots.symm

private theorem valid : Footer.FlatInt32Valid 77 32 metadata where
  version := .inr rfl
  depthFits := by decide
  schema := by
    refine ⟨_, _, rfl, rfl, rfl, .inl rfl, rfl, by decide, by decide, ?_⟩
    simp [fields, Footer.FlatType.physical]
  rows := rfl
  groups := by
    intro g mem
    cases List.mem_singleton.mp mem
    refine ⟨by decide, by decide, rfl, ?_⟩
    simp [group, chunk, FlatScan.Snappy.V2.Examples.column, Footer.ColumnBounds,
      Footer.OptionalInterval, Footer.DataInterval]

private def file : File limits where
  bytes := source
  footer := ⟨77, 138⟩
  metadata := metadata
  framed := by constructor <;> decide +kernel
  wire := by rw [show Footer.footerLength source = 61 by decide +kernel]; exact fileWire
  valid := valid
  root := "s"
  fields := fields
  shape := rfl
  parts := [rows]
  ordered := .cons ordered .nil

private theorem fits : file.Fits ⟨73, 92⟩ := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro g hg
    cases List.mem_singleton.mp hg
    constructor <;> decide
  · intro g hg c hc
    cases List.mem_singleton.mp hg
    cases List.mem_singleton.mp hc
    exact fun _ => ⟨le_refl _, le_refl _⟩

private theorem layout : file.LayoutRead := by
  apply file.layout_iff.mp
  constructor
  · intro g hg i c hc u w
    cases List.mem_singleton.mp hg
    cases List.mem_singleton.mp (List.mem_of_getElem? hc)
    have bad := (Chunk.Wire.frames (chunk := .prior (.uncompressed u)) w).1
    change (1 : Int) = 0 at bad
    contradiction
  · intro g hg
    cases List.mem_singleton.mp hg
    exact ⟨rfl, .inr rfl⟩
  · exact ⟨[⟨4, 77⟩], by decide +kernel, by simp⟩

public theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits ⟨73, 92⟩ ∧ f.LayoutRead) ∧
    readAll limits ⟨73, 92⟩ source = .ok ⟨schema fields, ⟨[AlignedColumns.ofRows rows], .eos⟩⟩ ∧
    (readAll limits ⟨73, 92⟩ source).collect = .ok ⟨⟨schema fields, rows⟩, .eos⟩ :=
  ⟨⟨file, rfl, rfl, fits, layout⟩, file.readAll_eos fits⟩

public theorem refusals :
    Snapshot.FlatInt32Dictionary.V2.Codec.readAll limits ⟨73, 92⟩ source =
      .ok ⟨schema fields, ⟨[], .readError (.decode 0 (.column 0 "x" (.column .missingDictionary)))⟩⟩ ∧
    readAll limits ⟨73, 91⟩ source =
      .ok ⟨schema fields, ⟨[], .readError (.decode 0 (.plain 0 "x" .expandedLimit))⟩⟩ := by
  obtain ⟨sn, checked, bytes, pos, md, opened, _⟩ := file.readGroups fits
  obtain ⟨count, found⟩ := Snapshot.check_groups checked
  rw [md] at count found
  have split : List.range sn.groupCount = [] ++ 0 :: [] := by rw [count]; rfl
  have at_ : sn.groupAt 0 = some group := found 0
  constructor
  · apply Snapshot.FlatInt32Dictionary.V2.Codec.readAll_first_error (parts := []) opened split rfl
    simp only [Snapshot.Checked.readGroup, at_]
    rfl
  · apply readAll_first_error (parts := []) opened split rfl
    simp only [Snapshot.Checked.readGroup, at_]
    have run : readColumn limits ⟨73, 91⟩ sn.bytes sn.footer.start 12 0 ⟨"x", .optional⟩ chunk =
        .error (.plain 0 "x" .expandedLimit) := by
      rw [bytes, pos, (snappy_plain 0 (c := chunk) rfl rfl).1]
      exact congrArg (Except.mapError (Error.plain 0 "x")) (FlatScan.Snappy.V2.Examples.boundaries tail).2.1
    have failed : decodeGroup limits ⟨73, 91⟩ file.fields sn 0 group = .error (.plain 0 "x" .expandedLimit) :=
      Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.decodeGroup_first_error 0
        (before := []) (after := []) (c := chunk) (field := ⟨"x", .optional⟩) (i := 0)
        rfl (by decide) (by decide) (by decide) rfl (by simp) run
    simp only [failed]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Fixture
