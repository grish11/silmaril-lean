module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Defs
import Silmaril.Formats.Compression.Lossless.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
open Silmaril.Formats.Parquet.PageBody (table)

variable {codecId : Int} {source : Silmaril.Formats.Bytes}

/-- There is no level prefix on a required page, so the effective codec
relates the whole stored body to the PLAIN value region. -/
private theorem expansion {counts : V2Counts} {sizes : ScalarPage.Sizes} {flag : Bool}
    {stored : List UInt8} {slots : List (Option Int32)}
    (h : RequiredV2PageWith table codecId sizes counts (some flag) stored slots) :
    ∃ values, table.interpret (ScalarPage.v2Codec codecId (some flag)) stored values ∧
      RequiredV2Int32 counts [] values slots := by
  obtain ⟨levels, values, body, plain⟩ := h
  obtain ⟨_, _, _, _, _, version, _, _, _, encoded, split, slice⟩ := body
  cases version
  have empty := plain.2.1
  subst levels
  simp only [List.nil_append] at split
  subst encoded
  exact ⟨values, Lossless.decodes_iff_interpret.mp slice.2.2, plain⟩

private theorem frameUnique {f : Page.Frame} {xs ys : List (Option Int32)}
    (h : FramePage table codecId source f xs) (k : FramePage table codecId source f ys)
    (law : ∀ m, pageMeta f.value = some m →
      (table.interpret (ScalarPage.v2Codec codecId (some m.isCompressed))).Lawful) : xs = ys := by
  obtain ⟨m, hm, left⟩ := h
  obtain ⟨m', hm', right⟩ := k
  cases Option.some.inj (hm.symm.trans hm')
  obtain ⟨_, hx, px⟩ := expansion left
  obtain ⟨_, hy, py⟩ := expansion right
  rw [law m hm hx hy] at px
  exact required_unique px py

private theorem rawUnique :
    Relator.RightUnique (fun f slots =>
      (pageMeta f.value).map PageMeta.isCompressed = some false ∧
        FramePage table codecId source f slots) := by
  rintro f _ _ ⟨raw, h⟩ ⟨_, k⟩
  apply frameUnique h k
  intro m hm
  simp only [hm, Option.map_some, Option.some.injEq] at raw
  rw [raw]
  exact fun hx hy => Eq.trans hx (Eq.symm hy)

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
  have same : pages = pages' := rawUnique.forall₂
    ((List.forall₂_and_left frames pages).2 ⟨flags, hp⟩)
    ((List.forall₂_and_left frames pages').2 ⟨flags, hq⟩)
  rw [same]

theorem change_codec_of_raw {codecId other : Int} {framing : Page.Limits}
    {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat} {slots : List (Option Int32)}
    (h : ChunkBytes table codecId framing source chunk numRows slots)
    (raw : UncompressedPages framing source chunk) :
    ChunkBytes table other framing source chunk numRows slots := by
  obtain ⟨frames, wire, flags⟩ := raw
  obtain ⟨_, pages, left, hp, order, count⟩ := h
  rw [left.unique wire] at hp
  refine ⟨frames, pages, wire, ?_, order, count⟩
  apply ((List.forall₂_and_left frames pages).2 ⟨flags, hp⟩).imp
  rintro f _ ⟨flag, m, hm, levels, values, body, plain⟩
  simp only [hm, Option.map_some, Option.some.injEq] at flag
  refine ⟨m, hm, levels, values, ?_, plain⟩
  obtain ⟨_, _, _, _, _, version, stored, expanded, size, encoded, split, slice⟩ := body
  cases version
  refine ⟨_, _, _, _, _, rfl, stored, expanded, size, encoded, split, ?_⟩
  rw [flag] at slice ⊢
  exact slice

/-- Both effective codecs are right-unique, so no restriction on the
sequence of page compression flags is needed. -/
theorem unique_of_lawful {framing : Page.Limits} {chunk : Footer.Span}
    {numRows : Nat} {xs ys : List (Option Int32)}
    (h : ChunkBytes table codecId framing source chunk numRows xs)
    (k : ChunkBytes table codecId framing source chunk numRows ys)
    (law : ∀ flag, (table.interpret (ScalarPage.v2Codec codecId (some flag))).Lawful) : xs = ys := by
  have unique : Relator.RightUnique (FramePage table codecId source) :=
    fun _ _ _ hp hq => frameUnique hp hq (fun m _ => law m.isCompressed)
  obtain ⟨_, _, left, hp, rfl, _⟩ := h
  obtain ⟨_, _, right, hq, rfl, _⟩ := k
  rw [left.unique right] at hp
  rw [unique.forall₂ hp hq]

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique
