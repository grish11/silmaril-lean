module

public import Silmaril.Formats.Feather.Lattice.Lossless.Date32.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32.Record
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32.File

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Date32

open Arrow

/-- The native civil-date observation retains every signed day and null. -/
theorem recover (days : Days) :
    (civil days).map (fun x => x.bind DateInterop.Date32.ofCivil?) = days :=
  Proofs.Formats.Feather.Lattice.Lossless.Date32.recover days

/-- Exact per-record contract under the geometric bounds of the file index.
The converse includes the independent RecordBatch metadata and physical words. -/
theorem record_iff {limits : Limits} {input : KBytes} {b : FileBlock} {days : Days} (name : String)
    (wf : input.wf = true) (size : 8 ≤ b.metadataLength)
    (aligned : (b.offset + b.metadataLength) % 8 = 0)
    (padded : b.bodyLength % 8 = 0) (inside : b.endOffset ≤ input.len) :
    DateFile.readRecord limits input (field name) b = .ok (civil days) ↔
      Nonempty (RecordAt limits input b days) :=
  ⟨Proofs.Formats.Feather.Lattice.Lossless.Date32.of_record wf,
    fun ⟨w⟩ =>
      Proofs.Formats.Feather.Lattice.Lossless.Date32.read_record w name wf size aligned padded inside⟩

variable {limits : ObservationLimits} {input : KBytes} {name : String} {batches : List Days}

/-- Independent whole-file evidence suffices for sequential traversal and
every indexed lookup, including empty records and out-of-range indices. -/
theorem reads (w : FileAt limits input name batches) : Reads w :=
  Proofs.Formats.Feather.Lattice.Lossless.Date32.reads w

/-- The bytes determine the name, signed slots and original batch cuts. -/
theorem unique {other : String} {more : List Days}
    (a : FileAt limits input name batches) (b : FileAt limits input other more) :
    name = other ∧ batches = more :=
  Proofs.Formats.Feather.Lattice.Lossless.Date32.unique a b

/-- The Scan retains the date feature, field name and every row in order. -/
theorem scan_exact (name : String) (batches : List Days) :
    (scan name batches).rowCount = batches.flatten.length ∧
      Ordered.toColumns (scan name batches) = [column name batches.flatten] :=
  ⟨Ordered.rowCount_ofColumns _, Ordered.toColumns_ofColumns _⟩

/-- Both versions read as witnessed. Their shared Scan tables agree exactly
when V1 has the single date-tagged INT32 column and all rows match in order. -/
theorem agreement {a : KBytes} {framing : V1.LegacyFraming a} {table : V1.Table}
    {cells : List V1.Physical.Cells} {cols : List V1.Physical.PhysicalColumn}
    (v1 : V1.Physical.Wire framing table cells cols) (v2 : FileAt limits input name batches) :
    let x := Ordered.ofColumns table.numRows cols (Ordered.wire_aligned v1)
    Ordered.relation (Relational.kbytesOctets a) x ∧
      V1.Physical.readFile framing = .ok (Ordered.toColumns x) ∧ Reads v2 ∧
      (x = scan name batches ↔ table.numRows = batches.flatten.length ∧
        cols = [column name batches.flatten]) :=
  Proofs.Formats.Feather.Lattice.Lossless.Date32.agreement v1 v2

end Silmaril.Formats.Feather.Lattice.Lossless.Date32
