module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.ExampleBytes
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Mixed

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Examples

open Silmaril.Relational
open Ordered.V2Plain.Binary (row)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback)

/-- The original group omits field 6. If present, it must count
56 stored bytes. Duplicating that group would reuse both chunks. -/
theorem layout_boundary :
    ∃ (file : File limits) (g : Footer.RowGroup),
      file.bytes = source ∧ file.metadata.rowGroups = [g] ∧ file.LocalLayout ∧
      g.totalByteSize = 54 ∧ g.totalCompressedSize = none ∧
      Layout.GroupTotals { g with totalCompressedSize := some 56 } ∧
      ¬ Layout.GroupTotals { g with totalCompressedSize := some 55 } ∧
      ¬ Layout.GroupTotals { g with totalByteSize := 53 } ∧
      ¬ Layout.DisjointChunks file.footer.start [g, g] :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Mixed.layout_boundary

/-- Touching endpoints, gaps and reversed order are allowed.
Sharing even one byte is excluded. -/
theorem span_boundary :
    ([⟨33, 60⟩, ⟨91, 120⟩, ⟨64, 91⟩, ⟨4, 33⟩] : List Footer.Span).Pairwise Layout.Separate ∧
      ¬ Layout.Separate ⟨4, 34⟩ ⟨33, 60⟩ := by
  unfold Layout.Separate
  decide

/-- At offset 135, changing Compact field 6 from 54 to 52 declares
26 bytes for b instead of 27 (21 header, 2 levels, 4 PLAIN).
The reader still admits the same table. No alternative independent
witness at these limits can satisfy the expanded-size rule. -/
theorem size_boundary :
    let incorrect := Bytes.ofList (source.toList.set 135 52)
    ∃ good bad : File limits, good.bytes = source ∧ good.ExactSizes ∧
      bad.bytes = incorrect ∧ bad.denote = good.denote ∧
      Ordered.Codec.readFile limits incorrect = .ok good.denote ∧
      ¬ ∃ other : File limits, other.bytes = incorrect ∧ other.ExactSizes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Mixed.size_boundary

/-- The mixed-codec file has the same table as the original 154-byte file. -/
theorem mixed_read : source.length = 156 ∧
    ∃ rows : Scan.Table Ordered.V2Plain.Examples.schema WholeFile.Value,
      Ordered.Codec.readFile limits source = .ok ⟨Ordered.V2Plain.Examples.schema, rows⟩ ∧
      Ordered.readFile Ordered.V2Plain.Examples.limits Ordered.V2Plain.Examples.source =
        .ok ⟨Ordered.V2Plain.Examples.schema, rows⟩ ∧
      rows.map (Ordered.V2Plain.Binary.row ⟨2, Fin.rev⟩) =
        [[none, some (.int32 5)], [some (.binary []), none]] :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Mixed.mixed_read

/-- Feed the projected ordered rows to the checked native writer directly.
The physical tree converter still requires codec 0 on Binary leaves. -/
theorem mixed_ipc :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 4
        schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 40 } } }
    let q : Scan.Projection Ordered.V2Plain.Examples.schema := ⟨2, Fin.rev⟩
    ∃ (rows : Scan.Table Ordered.V2Plain.Examples.schema WholeFile.Value) (bytes : KBytes),
      Ordered.Codec.readFile limits source = .ok ⟨Ordered.V2Plain.Examples.schema, rows⟩ ∧
      emit output (Ordered.V2Plain.Binary.schema q) [⟨rows.length, rows.map (row q)⟩] = .ok bytes ∧
      bytes.len = 520 ∧ Readback output (Ordered.V2Plain.Binary.schema q)
        [⟨2, [[none, some (.int32 5)], [some (.binary []), none]]⟩] bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Mixed.mixed_ipc

/-- The raw zero length word is valid when compression is explicitly off.
Under the default it looks like an empty Snappy block with trailing bytes. -/
theorem flag_matters :
    let sizes : Payload.Bounds := ⟨4, 4, 4, 4, 0⟩
    Payload.decode sizes (ScalarPage.v2Codec 1 (some false)) [0, 0, 0, 0] = .ok [0, 0, 0, 0] ∧
      Payload.decode sizes (ScalarPage.v2Codec 1 none) [0, 0, 0, 0] = .error (.trailingInput .snappy) := by
  exact ⟨rfl, rfl⟩

/-- The same block refuses insufficient stored or expanded budgets.
A copy at distance zero is malformed even at both exact budgets. -/
theorem block_refusals :
    let block := [4, 0, 0, 10, 1, 0]
    Payload.decode ⟨6, 5, 4, 4, 0⟩ 1 block = .error .compressedLimit ∧
      Payload.decode ⟨6, 6, 4, 3, 0⟩ 1 block = .error .outputLimit ∧
      Payload.decode ⟨6, 6, 4, 4, 0⟩ 1 [4, 0, 0, 10, 0, 0] = .error (.malformed .snappy) := by
  exact ⟨rfl, rfl, rfl⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Examples
