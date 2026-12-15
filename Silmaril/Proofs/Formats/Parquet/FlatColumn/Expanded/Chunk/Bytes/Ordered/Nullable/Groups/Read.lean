module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Read.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Converse.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Converse.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Unique.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Read

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open OrderedInt32

private theorem ok_of_some {ε α : Type} {result : Except ε α} {x : α}
    (h : result.toOption = some x) : result = .ok x := by
  cases result <;> simp_all [Except.toOption]

theorem column_read_eq {ε : Type} {C : PageBody.Checked PageBody.table ε}
    {limits : ScalarPage.Limits} {framing : Page.Limits} {snapshot : Snapshot.Checked}
    {name : String} {layout : Layout} {b : Binding snapshot ⟨name, .int32, layout⟩}
    {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {s : Footer.Span}
    {codec : RequiredChunk.ChunkCodec} {slots observed : List (Option Int32)}
    (h : Column framing g c s codec slots layout b)
    (group : snapshot.groupAt j = some g) (pos : g.columns[b.columnOrdinal]? = some c)
    (run : readAt C limits framing b j = some observed) : observed = slots := by
  obtain ⟨span, info, _⟩ := h.facts
  have pin : c.metadata.codec = codec.id := info.2.2.2.1
  simp only [readAt, group, bind, Option.bind, pos, span, pin] at run
  cases layout
  · obtain ⟨vs, rfl, k⟩ := h
    obtain ⟨_, _, wire, _⟩ := k.2.1
    have read := RequiredChunk.read_sound_of_wire C wire (ok_of_some run)
    exact read.unique_of_lawful k.2.1 codec.lawful
  · obtain ⟨_, wire, _⟩ := h.2.1
    have read := OptionalChunk.read_sound_of_wire C wire (ok_of_some run)
    exact OptionalChunk.ChunkBytes.unique codec read h.2.1

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Read
