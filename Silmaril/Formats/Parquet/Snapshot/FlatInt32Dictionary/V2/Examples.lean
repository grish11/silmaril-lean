module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.ExampleBytes
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Examples

open Silmaril.Relational

/-- A complete strict footer and two independently framed dictionaries.
ID zero resolves to 7 in the first group and 9 in the second. -/
theorem twoGroups :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits) ∧
    readAll limits (ToIpc.schema fields) source = .ok ⟨ToIpc.schema fields,
      ⟨[AlignedColumns.ofRows (part false), AlignedColumns.ofRows (part true)], .eos⟩⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture.twoGroups

/-- Moving the first-data offset one byte into the second group's data header
passes the interval check but fails native column admission. -/
theorem wrongOffset :
    let c := { chunk true with metadata := { (chunk true).metadata with dataPageOffset := 63 } }
    Footer.ColumnBounds 86 c ∧ Internal.scanGroup limits source 86 fields
      { group true with columns := [c] } = .error (.column 0 "x" (.dictionary .dataOffset)) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture.wrongOffset

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Examples
