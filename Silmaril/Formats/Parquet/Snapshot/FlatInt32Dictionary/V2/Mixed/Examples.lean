module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.ExampleBytes
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Fixture

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Examples

open Silmaril.Relational
open V2.Examples (fields)

/-- The same required leaf changes mode between groups. ID zero
selects 7 in the first group. Two PLAIN pages give 9 and -3 in the next. -/
theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits) ∧
    readAll limits (ToIpc.schema fields) source =
      .ok ⟨ToIpc.schema fields, ⟨parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll limits (ToIpc.schema fields) source).collect = .ok ⟨⟨ToIpc.schema fields, parts.flatten⟩, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Fixture.strict

/-- A bogus dictionary offset passes interval checks. The second
column read returns the dictionary error without retrying PLAIN. -/
theorem wrong_mode :
    let bad := { chunk with metadata := { chunk.metadata with dictionaryPageOffset := some 45 } }
    Footer.ColumnBounds 95 bad ∧
      Internal.readColumn limits source 95 ⟨"x", .required⟩ 2 bad = .error (.dictionary .dictionaryOffset) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Fixture.wrong_mode

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Examples
