module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
open Silmaril.Formats.Parquet.PageBody (table)

variable {codecId : Int} {source : Silmaril.Formats.Bytes}

/-- Required pages have no level prefix. With the flag off, codec 0 in the
default table leaves the entire stored body unchanged. -/
private theorem rawPage {counts : V2Counts} {sizes : ScalarPage.Sizes}
    {stored : List UInt8} {slots : List (Option Int32)}
    (h : RequiredV2PageWith table codecId sizes counts (some false) stored slots) :
    RequiredV2Int32 counts [] stored slots := by
  obtain ⟨levels, values, body, plain⟩ := h
  obtain ⟨_, _, _, _, flag, version, _, _, _, encoded, split, slice⟩ := body
  cases version
  have empty := plain.2.1
  subst levels
  simp only [List.nil_append] at split
  subst encoded
  obtain ⟨e, lookup, related⟩ := slice.2.2
  change some (PageBody.Expands .uncompressed) = some e at lookup
  cases Option.some.inj lookup
  change values = stored at related
  exact related ▸ plain

private theorem frameUnique :
    Relator.RightUnique (fun f slots =>
      (pageMeta f.value).map PageMeta.isCompressed = some false ∧
        FramePage table codecId source f slots) := by
  rintro f _ _ ⟨raw, m, hm, h⟩ ⟨_, m', hm', h'⟩
  cases Option.some.inj (hm.symm.trans hm')
  simp only [hm, Option.map_some, Option.some.injEq] at raw
  rw [raw] at h h'
  exact required_unique (rawPage h) (rawPage h')

theorem unique_uncompressed {framing : Page.Limits} {chunk : Footer.Span}
    {numRows : Nat} {xs ys : List (Option Int32)}
    (h : ChunkBytes table codecId framing source chunk numRows xs)
    (k : ChunkBytes table codecId framing source chunk numRows ys)
    (raw : UncompressedPages framing source chunk) : xs = ys := by
  obtain ⟨frames, wire, flags⟩ := raw
  obtain ⟨_, pages, left, hp, rfl, _⟩ := h
  obtain ⟨_, pages', right, hq, rfl, _⟩ := k
  rw [left.unique wire] at hp
  rw [right.unique wire] at hq
  have same : pages = pages' := frameUnique.forall₂
    ((List.forall₂_and_left frames pages).2 ⟨flags, hp⟩)
    ((List.forall₂_and_left frames pages').2 ⟨flags, hq⟩)
  rw [same]

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique
