module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Unique

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk

theorem unique_of_lawful {t : Lossless.Table Lossless.Bytes Int} {codecId : Int}
    {framing : Page.Limits} {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {n m : Nat} {xs ys : List (Option Int32)}
    (h : ChunkBytes t codecId framing source chunk n xs)
    (k : ChunkBytes t codecId framing source chunk m ys)
    (law : ∀ flag, (t.interpret (ScalarPage.v2Codec codecId (some flag))).Lawful) : xs = ys := by
  have unique : Relator.RightUnique (FramePage t codecId source) := by
    rintro _ _ _ ⟨a, ha, left⟩ ⟨b, hb, right⟩
    cases Option.some.inj (ha.symm.trans hb)
    exact left.unique_of_lawful right (law a.isCompressed)
  obtain ⟨_, first, _, _, _, pages, hp, rfl, _⟩ := h
  obtain ⟨_, second, _, _, _, pages', hq, rfl, _⟩ := k
  rw [first.unique second] at hp
  rw [unique.forall₂ hp hq]

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Unique
