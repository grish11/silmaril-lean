module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.ExampleBytes
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Fixture

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Examples

open Silmaril.Relational
open ToIpc (schema)

/-- The two original pages in a strict file yield twelve ordered rows and EOS. -/
theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits ⟨73, 92⟩ ∧ f.LayoutRead) ∧
    readAll limits ⟨73, 92⟩ source = .ok ⟨schema fields, ⟨[AlignedColumns.ofRows rows], .eos⟩⟩ ∧
    (readAll limits ⟨73, 92⟩ source).collect = .ok ⟨⟨schema fields, rows⟩, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Fixture.strict

/-- On identical bytes the previous source refuses the missing dictionary.
Lowering the expanded cap by one byte fails in the new source. Neither publishes a batch. -/
theorem refusals :
    Snapshot.FlatInt32Dictionary.V2.Codec.readAll limits ⟨73, 92⟩ source =
      .ok ⟨schema fields, ⟨[], .readError (.decode 0 (.column 0 "x" (.column .missingDictionary)))⟩⟩ ∧
    readAll limits ⟨73, 91⟩ source =
      .ok ⟨schema fields, ⟨[], .readError (.decode 0 (.plain 0 "x" .expandedLimit))⟩⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Fixture.refusals

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Examples
