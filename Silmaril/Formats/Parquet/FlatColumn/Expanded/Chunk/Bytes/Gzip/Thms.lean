module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Selected.Defs
import Silmaril.Formats.Compression.Lossless.Codecs.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique

/-! Ordered values of a flat REQUIRED V2 PLAIN INT32 column declaring GZIP.
Each serialized page header selects GZIP or the identity independently. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk

open Silmaril.Formats.Compression.Lossless
open PageBody (table)

variable {framing : Page.Limits} {xs ys : List (Option Int32)}

/-- Codec 2 determines the ordered slots for any mix of compressed and raw pages. -/
theorem ChunkBytes.unique_gzip {source : Silmaril.Formats.Bytes} {chunk : Footer.Span}
    {numRows : Nat}
    (h : ChunkBytes table 2 framing source chunk numRows xs)
    (k : ChunkBytes table 2 framing source chunk numRows ys) : xs = ys :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Unique.unique_of_lawful h k
    (fun | false => Codecs.identity_lawful | true => Codecs.gzipFile_lawful)

/-- The same binding selects the same group, column and span. Only the
footer codec is fixed here, with no premise about individual page flags. -/
theorem SelectedChunk.unique_gzip {snapshot : Snapshot.Checked} {name : String}
    {binding : Binding snapshot ⟨name, .int32, .required⟩}
    {g g' : Footer.RowGroup} {c c' : Footer.ColumnChunk} {span span' : Footer.Span}
    (h : SelectedChunk table framing binding g c span xs)
    (k : SelectedChunk table framing binding g' c' span' ys)
    (gzip : c.metadata.codec = 2) : xs = ys := by
  cases Option.some.inj (h.groupAt.symm.trans k.groupAt)
  cases (List.cons.inj (h.columns.symm.trans k.columns)).1
  cases Option.some.inj (h.span.symm.trans k.span)
  exact ChunkBytes.unique_gzip (gzip ▸ h.bytes) (gzip ▸ k.bytes)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk
