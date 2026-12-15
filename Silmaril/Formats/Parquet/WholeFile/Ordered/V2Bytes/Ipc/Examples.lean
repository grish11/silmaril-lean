module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Examples

open Arrow.RecursiveSchema.Binary.Stream.Writer (Readback)
open V2Bytes.Examples (limits source)
open V2Bytes.Examples renaming schema → expected, batch → sourceBatch

/-- The unchanged 289-byte PyArrow file yields two positional Binary records. -/
theorem original :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 3
        schema := { depth := 1, ipc := { batches := 2, fields := 1, rows := 3, metadataBytes := 168, bodyBytes := 32 } } }
    let bytes := wire [sourceBatch false, sourceBatch true]
    convert limits output expected (source 0) = .ok bytes ∧
      bytes.len = 584 ∧ Readback output ⟨[.node "b" true .binary []]⟩
        [⟨3, [[some (.binary [255, 97])], [none], [some (.binary [255, 98])]]⟩,
         ⟨3, [[some (.binary [128, 97])], [none], [some (.binary [128, 98])]]⟩] bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Fixture.original

/-- One byte below the padded body size refuses the first record. -/
theorem short_body :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 3
        schema := { depth := 1, ipc := { batches := 2, fields := 1, rows := 3, metadataBytes := 168, bodyBytes := 31 } } }
    convert limits output expected (source 0) = .error (.writer (.batch 0 (.ipc (.limit .bodyBytes)))) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Fixture.short_body

/-- The synthetic mutation at byte 83 fails in group two, even if the
writer limits would already have refused the first group. -/
theorem later_error (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    convert limits ipc expected (source 2) = .error (.source
      (.decode 1 (.column (.page 1 0 "b" 0 53 (.decode (some (.byteArray .nonzeroFirstPrefix))))))) :=
  read_error V2Bytes.Examples.later_error

/-- The synthetic wrong stored total at byte 239 fails the separate layout
check and leaves the converter result unchanged at every output budget. -/
theorem wrong_total (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    Layout.check limits expected Layout.Examples.shortSource = false ∧
      convert limits ipc expected Layout.Examples.shortSource = convert limits ipc expected (source 0) := by
  refine ⟨Layout.Examples.wrong_total.2.2.1, ?_⟩
  unfold convert
  rw [Layout.Examples.wrong_total.2.2.2]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Examples
