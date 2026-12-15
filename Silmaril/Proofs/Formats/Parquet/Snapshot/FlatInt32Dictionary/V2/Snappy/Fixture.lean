module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.ExampleBytes
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Source.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Thms
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Examples
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Footer
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Reader.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary.ToIpc (schema)
open Snapshot.FlatInt32Dictionary.V2.Snappy Snapshot.FlatInt32Dictionary.V2.Snappy.Examples

private theorem groupWire : GroupWire limits source 97 fields Examples.group part := by
  obtain ⟨d, i, p, w, _, _, _, _, _, accounted, _, _, _, decoded, _⟩ :=
    DictionaryChunk.V2.Snappy.Examples.chunk true tail
  intro j
  have : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
  cases j with
  | mk j hj =>
    simp only at this
    subst j
    refine ⟨chunk, _, d, [i, p], rfl, w, w.declared_iff.mpr accounted, ?_⟩
    simpa [part, List.map_map, Function.comp_def] using Except.ok.inj (decoded.symm.trans w.slots.2.2.1)

private theorem valid : Footer.FlatInt32Valid 97 32 metadata where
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
    simp [Examples.group, chunk, DictionaryChunk.V2.Snappy.Examples.column, DictionaryChunk.V2.Snappy.Examples.stop,
      DictionaryChunk.V2.Fallback.Examples.column, DictionaryChunk.V2.Examples.column,
      Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

private def file : File limits where
  bytes := source
  footer := ⟨97, 161⟩
  metadata := metadata
  framed := by constructor <;> decide +kernel
  wire := by rw [show Footer.footerLength source = 64 by decide +kernel]; exact fileWire
  valid := valid
  root := "s"
  fields := fields
  shape := rfl
  parts := [part]
  ordered := .cons groupWire .nil

private theorem fits : file.Fits ⟨93, 89⟩ := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp [file, metadata, Examples.group, fields, limits]
  · intro g hg c hc
    cases List.mem_singleton.mp hg
    cases List.mem_singleton.mp hc
    exact ⟨le_rfl, le_rfl⟩

private theorem layout : file.LayoutRead := by
  apply file.layout_iff.mp
  constructor
  · intro g hg
    cases List.mem_singleton.mp hg
    exact ⟨rfl, .inr rfl⟩
  · exact ⟨[⟨4, 97⟩], by decide +kernel, by simp⟩

public theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits ⟨93, 89⟩ ∧ f.LayoutRead) ∧
    readAll limits ⟨93, 89⟩ source = .ok ⟨schema fields, ⟨[AlignedColumns.ofRows part], .eos⟩⟩ ∧
    (readAll limits ⟨93, 89⟩ source).collect = .ok ⟨⟨schema fields, part⟩, .eos⟩ :=
  ⟨⟨file, rfl, rfl, fits, layout⟩, file.readAll_eos fits⟩

public theorem expanded_limit :
    readAll limits ⟨93, 88⟩ source =
      .ok ⟨schema fields, ⟨[], .readError (.decode 0 (.column 0 "x" .expandedLimit))⟩⟩ := by
  obtain ⟨sn, checked, bytes, footer, md, opened, _⟩ := file.readGroups fits
  obtain ⟨count, at_⟩ := Snapshot.check_groups checked
  rw [md] at count at_
  change sn.groupCount = 1 at count
  have found : sn.groupAt 0 = some Examples.group := at_ 0
  change openFile limits source = .ok (sn, fields) at opened
  have fail : decodeGroup limits ⟨93, 88⟩ fields sn 0 Examples.group =
      .error (.column 0 "x" .expandedLimit) := by
    unfold decodeGroup
    have bad := (DictionaryChunk.V2.Snappy.Scanner.Examples.limits_refused tail).2
    change DictionaryChunk.V2.Snappy.Scanner.scanColumn limits.dictionary ⟨93, 88⟩ source 97
      ⟨"x", .optional⟩ 8 chunk.metadata = .error .expandedLimit at bad
    have failField : readField limits ⟨93, 88⟩ source 97 8 ((⟨"x", .optional⟩, chunk), 0) =
        .error (.column 0 "x" .expandedLimit) := by
      simp [readField, bad, Except.mapError, Bind.bind, Except.bind]
    change sn.bytes = source at bytes
    change sn.footer = ⟨97, 161⟩ at footer
    have size : ¬ limits.plain.groups.maxRows < 8 := by decide
    have cells : ¬ limits.plain.groups.maxCells < 8 := by decide
    simp [bytes, footer, Examples.group, fields, size, cells, List.mapM_cons, failField, Bind.bind, Except.bind]
  simp only [readAll, opened, Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, count, Reader.denoteGroups, Snapshot.Checked.readGroup, found, fail]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Fixture
