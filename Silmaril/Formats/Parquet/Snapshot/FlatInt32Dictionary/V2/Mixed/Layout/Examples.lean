module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Checks

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Examples

open Silmaril.Relational
open V2.Mixed.Examples
open V2.Examples (fields)
open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks)

/-- The unchanged strict file has a 41-byte dictionary chunk and a
50-byte dictionary-free chunk. Both satisfy layout and reach EOS. -/
theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.LocalLayout ∧ f.LayoutRead) ∧
    readAll limits (ToIpc.schema fields) source =
      .ok ⟨ToIpc.schema fields, ⟨parts.map AlignedColumns.ofRows, .eos⟩⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Checks.strict

/-- Understating the second chunk by one expanded byte passes interval
and slot checks but fails accounting on the very frames read. -/
theorem wrong_expanded :
    let bad := { chunk with metadata := { chunk.metadata with totalUncompressedSize := 49 } }
    Footer.ColumnBounds 95 bad ∧
      ∃ v fs, Internal.readColumn limits source 95 ⟨"x", .required⟩ 2 bad = .ok v ∧
        v.cells.toList = [some 9, some (-3)] ∧
        Page.readChunk limits.plain.groups.page source ⟨45, 95⟩ = .ok fs ∧
        ¬ V2.Layout.Accounted bad.metadata fs :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Checks.wrong_expanded

/-- Touching spans in reverse order are allowed. A repeated span
or a one-byte group discrepancy fails its respective check. -/
theorem boundaries :
    GroupTotals { group with totalCompressedSize := some 50 } ∧
    ¬ GroupTotals { group with totalCompressedSize := some 49 } ∧
    ¬ GroupTotals { group with totalByteSize := 49 } ∧
    DisjointChunks 95 [group, V2.Examples.group false] ∧
    ¬ DisjointChunks 95 [V2.Examples.group false, group, group] :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Checks.boundaries

/-- A zero-row optional page has a PLAIN header but no levels.
The scanner admits an empty declaration. Tag 0 suffices for coverage. -/
theorem zero_rows :
    ∃ (s : Bytes) (c : Footer.ColumnChunk) (f : Page.Frame) (v : FlatScan.ColumnValues 0),
      c.metadata.dictionaryPageOffset = none ∧ c.metadata.encodings = [] ∧
      Page.columnSpan 25 c.metadata = some ⟨4, 25⟩ ∧
      f.value = ⟨0, 0, none, .dataV2 ⟨0, 0, 0, 0, 0, 0, true⟩⟩ ∧
      f.header = ⟨4, 25⟩ ∧ f.payload = ⟨25, 25⟩ ∧
      Page.readChunk limits.plain.groups.page s ⟨4, 25⟩ = .ok [f] ∧
      Internal.readColumn limits s 25 ⟨"x", .optional⟩ 0 c = .ok v ∧ v.cells.toList = [] ∧
      ¬ V2.Layout.Accounted c.metadata [f] ∧ V2.Layout.Accounted { c.metadata with encodings := [0] } [f] :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Checks.zero_rows

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Examples
