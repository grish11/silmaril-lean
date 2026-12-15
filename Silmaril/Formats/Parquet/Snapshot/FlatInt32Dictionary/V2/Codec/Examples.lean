module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.ExampleBytes
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Fixture

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Examples

open Silmaril.Relational
open ToIpc (schema)

/-- The strict 238-byte file switches from a Snappy dictionary to PLAIN
without a dictionary. Both original groups reach EOS in footer order. -/
theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits ⟨91, 89⟩ ∧ f.LayoutRead) ∧
    readAll limits ⟨91, 89⟩ source = .ok ⟨schema fields, ⟨parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll limits ⟨91, 89⟩ source).collect = .ok ⟨⟨schema fields, parts.flatten⟩, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Fixture.strict

/-- Changing only the second column's declared codec prevents a raw retry. -/
theorem wrong_codec :
    readColumn limits ⟨91, 89⟩ source 133 4 0 ⟨"x", .optional⟩
      { plain with metadata := { plain.metadata with codec := 2 } } =
        .error (.source (.column 0 "x" (.codec 2))) :=
  unsupported_codec 0 (by decide) (by decide)

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Examples
