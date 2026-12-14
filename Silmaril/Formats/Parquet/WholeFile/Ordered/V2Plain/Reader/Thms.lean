module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.File

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits)

/-- The actual ordered reader returns the independent schema and rows in
footer order. BYTE_ARRAY cells retain their opaque bytes and nullability. -/
theorem readFile_complete (fits : file.ReaderFits) :
    Ordered.readFile limits file.bytes = .ok file.denote :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.readFile_complete file fits

/-- On bytes with an eligible independent witness, the reader and the
lawful mixed relation identify exactly the same table. -/
theorem readFile_iff (fits : file.ReaderFits) (table : Silmaril.Relational.Scan.Observation String Value) :
    Ordered.readFile limits file.bytes = .ok table ↔
      V2Plain.valid limits.snapshot limits.column.framing file.bytes table := by
  rw [file.readFile_complete fits, file.valid_iff, Except.ok.injEq]
  exact eq_comm

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.File
