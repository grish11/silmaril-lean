module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Mixed.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Codec.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Mixed

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open MixedPair

variable {snapshot : Snapshot.Checked} {x y : String} {framing : Page.Limits}
  {xCol xCol' : Binding snapshot ⟨x, .int32, .required⟩} {yCol yCol' : Binding snapshot ⟨y, .int32, .optional⟩}
  {group group' : Footer.RowGroup} {kx ky kx' ky' : RequiredChunk.ChunkCodec}
  {xs xs' : List Int32} {ys ys' : List (Option Int32)} {rows : List (Int32 × Option Int32)}

theorem unique (h : Chunks framing xCol yCol group kx ky xs ys)
    (k : Chunks framing xCol' yCol' group' kx' ky' xs' ys') :
    kx = kx' ∧ ky = ky' ∧ xs = xs' ∧ ys = ys' := by
  cases Option.some.inj (h.groupAt.symm.trans k.groupAt)
  obtain ⟨_, _, _, _, a, left, right, _⟩ := h.columns
  obtain ⟨_, _, _, _, b, left', right', _⟩ := k.columns
  obtain ⟨rfl, tail⟩ := List.cons.inj (a.symm.trans b)
  cases (List.cons.inj tail).1
  exact ⟨RequiredChunk.ChunkCodec.id_injective (left.pinned.symm.trans left'.pinned),
    RequiredChunk.ChunkCodec.id_injective (right.pinned.symm.trans right'.pinned),
    left.unique left', right.unique right'⟩

theorem rows_iff (h : Chunks framing xCol yCol group kx ky xs ys) :
    Rows framing snapshot x y rows ↔ rows = xs.zip ys := by
  constructor
  · rintro ⟨_, _, _, _, _, k⟩
    obtain ⟨_, _, a, b⟩ := unique k h
    exact List.zip_of_prod a b
  · rintro rfl
    obtain ⟨_, _, _, _, _, left, right, _⟩ := h.columns
    have eq := left.length.trans right.length.symm
    refine ⟨xCol, yCol, group, kx, ky, ?_⟩
    rwa [List.map_fst_zip (Nat.le_of_eq eq), List.map_snd_zip (Nat.le_of_eq eq.symm)]

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Mixed
