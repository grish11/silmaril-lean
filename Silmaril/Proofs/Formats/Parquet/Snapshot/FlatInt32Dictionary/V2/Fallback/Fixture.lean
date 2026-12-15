module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.ExampleBytes
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Thms
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Examples
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Footer

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Fallback
open Snapshot.FlatInt32Dictionary.V2.Fallback.Examples
open DictionaryChunk.V2.Fallback (Data ColumnWire)

private theorem groupWire : GroupWire limits source 93 fields Examples.group part := by
  obtain ⟨d, i, p, w, _, _, _, slots⟩ := (DictionaryChunk.V2.Fallback.Examples.scan tail).1
  intro j
  have : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
  cases j with
  | mk j hj =>
    simp only at this
    subst j
    refine ⟨chunk, _, d, [.indexed i, .plain p], rfl, w, ?_⟩
    simpa [part, List.map_map, Function.comp_def, Data.slots] using slots.symm

private theorem valid : Footer.FlatInt32Valid 93 32 metadata where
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
    simp [Examples.group, chunk, DictionaryChunk.V2.Fallback.Examples.column, DictionaryChunk.V2.Examples.column,
      Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

private def file : File limits where
  bytes := source
  footer := ⟨93, 157⟩
  metadata := metadata
  framed := by constructor <;> decide +kernel
  wire := by rw [show Footer.footerLength source = 64 by decide +kernel]; exact fileWire
  valid := valid
  root := "s"
  fields := fields
  shape := rfl
  parts := [part]
  ordered := .cons groupWire .nil

private theorem fits : file.Fits := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, by decide, ?_⟩
  simp [file, metadata, Examples.group, fields, limits]

private theorem layout : file.LocalLayout := by
  constructor
  · intro g hg i c hc span d bs _
    cases List.mem_singleton.mp hg
    cases List.mem_singleton.mp (List.mem_of_getElem? hc)
    simp [Layout.Declared, Layout.Covers, chunk, DictionaryChunk.V2.Fallback.Examples.column,
      DictionaryChunk.V2.Examples.column]
  · intro g hg
    cases List.mem_singleton.mp hg
    exact ⟨rfl, .inr rfl⟩
  · exact ⟨[⟨4, 93⟩], by decide +kernel, by simp⟩

public theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits ∧ f.LocalLayout ∧ f.LayoutRead) ∧
    readAll limits (ToIpc.schema fields) source = .ok ⟨ToIpc.schema fields, ⟨[AlignedColumns.ofRows part], .eos⟩⟩ ∧
    (readAll limits (ToIpc.schema fields) source).collect = .ok ⟨⟨ToIpc.schema fields, part⟩, .eos⟩ := by
  obtain ⟨actual, eos, table⟩ := file.layout_eos layout fits
  exact ⟨⟨file, rfl, rfl, fits, layout, actual⟩, eos, table⟩

public theorem missing_tag :
    (∃ d i p, ColumnWire limits.dictionary source 93 ⟨"x", .optional⟩ 8 chunk.metadata ⟨4, 93⟩ d
        [.indexed i, .plain p] ∧ Layout.extent d [.indexed i, .plain p] = 89 ∧
        ¬ (∀ f ∈ [d.frame, i.frame, p.frame], V2.Layout.Advertises [0, 3] f)) ∧
    DictionaryChunk.scanColumn limits.dictionary source 93 ⟨"x", .optional⟩ 8
      { chunk.metadata with encodings := [0, 3] } = .ok DictionaryChunk.V2.Fallback.Examples.slots := by
  obtain ⟨⟨d, i, p, w, _⟩, scanned⟩ := DictionaryChunk.V2.Fallback.Examples.scan tail
  have size := (Layout.sizes w).2.2
  change (89 : Int) = ↑(Layout.extent d [.indexed i, .plain p]) at size
  refine ⟨⟨d, i, p, w, by omega, ?_⟩, (V2.Layout.scanColumn_declarations [0, 3] _).trans scanned⟩
  intro pages
  have ids := ((Layout.covers_iff w [0, 3]).mpr pages).2.1 i (.head _)
  simp at ids

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Fixture
