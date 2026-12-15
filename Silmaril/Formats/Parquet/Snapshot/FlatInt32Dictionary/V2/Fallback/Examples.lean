module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.ExampleBytes
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Fixture

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Examples

open Silmaril.Relational
open DictionaryChunk.V2.Fallback (ColumnWire PlainBlock Data)

/-- The strict footer binds the 89-byte optional chunk. The two
distinct page encodings contribute to one eight-row batch at EOS. -/
theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits ∧ f.LocalLayout ∧ f.LayoutRead) ∧
    readAll limits (ToIpc.schema fields) source = .ok ⟨ToIpc.schema fields, ⟨[AlignedColumns.ofRows part], .eos⟩⟩ ∧
    (readAll limits (ToIpc.schema fields) source).collect = .ok ⟨⟨ToIpc.schema fields, part⟩, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Fixture.strict

/-- Omitting tag 8 violates coverage of the strict fixture's original
frames even though the native scanner still returns the same slots. -/
theorem missing_tag :
    (∃ d i p, ColumnWire limits.dictionary source 93 ⟨"x", .optional⟩ 8 chunk.metadata ⟨4, 93⟩ d
        [.indexed i, .plain p] ∧ Layout.extent d [.indexed i, .plain p] = 89 ∧
        ¬ (∀ f ∈ [d.frame, i.frame, p.frame], V2.Layout.Advertises [0, 3] f)) ∧
    DictionaryChunk.scanColumn limits.dictionary source 93 ⟨"x", .optional⟩ 8
      { chunk.metadata with encodings := [0, 3] } = .ok DictionaryChunk.V2.Fallback.Examples.slots :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Fixture.missing_tag

/-- With only PLAIN data after the dictionary, tag 8 is unnecessary. -/
theorem plain_only (ps : List PlainBlock) (rows : Nat) :
    Layout.Covers .optional rows (ps.map Data.plain) [0, 3] ∧
    Layout.Covers .required rows (ps.map Data.plain) [0] := by
  simp [Layout.Covers]

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Examples
