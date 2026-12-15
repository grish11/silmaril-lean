module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Fixture

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Examples

open Arrow.Writer.FixedSizeBinary
open V2SplitFixed.Examples (limits source)
open V2SplitFixed.Examples renaming schema → sourceSchema

def output : Stream.Limits :=
  ⟨⟨{fields := 1, rows := 3, metadataBytes := 152, bodyBytes := 24, batches := 2}, 6, 6⟩, 512⟩

def groups := [batch (V2SplitFixed.Examples.batch false), batch (V2SplitFixed.Examples.batch true)]

/-- The unchanged PyArrow file with explicit REQUIRED root and cuts [3, 3]. -/
theorem writer :
    let bytes := Stream.wire (fields sourceSchema) groups
    convert limits output sourceSchema (source false) = .ok bytes ∧ bytes.len = 512 ∧
      Stream.read output bytes = .ok (Stream.expected (fields sourceSchema) groups) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Fixture.writer

theorem continuations :
    let t := Stream.expected (fields sourceSchema) groups
    t.schemaEnd = 136 ∧ t.records.map Record.Result.next = [320, 504] ∧ t.eosOffset = 504 := by
  decide +kernel

/-- A synthetic second mask claims three present cells in two cells' worth
of lanes. Even a zero target byte budget returns the original source error. -/
theorem later_error (o : Stream.Limits) :
    convert limits o sourceSchema (source true) = .error (.source
      (.decode 1 (.column (.page 1 0 "f" 0 36 (.decode (.split (.scalar .truncated))))))) ∧
      ∀ b, convert limits o sourceSchema (source true) ≠ .ok b :=
  read_error V2SplitFixed.Examples.later_error

theorem short_source :
    convert {limits with maxGroupCells := 2} output sourceSchema (source false) =
      .error (.source (.decode 0 .cells)) :=
  (read_error V2SplitFixed.Examples.short_cells).1

/-- Lower one aggregate target cap at a time on the unchanged source. -/
theorem short_target :
    let run := fun o => convert limits o sourceSchema (source false)
    run {output with maxBytes := 511} = .error (.target .bytes) ∧
      run {output with arrow.ipc.batches := 1} = .error (.target (.ipc (.limit .batches))) ∧
      run {output with arrow.totalRows := 5} = .error (.target (.ipc (.limit .totalRows))) ∧
      run {output with arrow.totalCells := 5} = .error (.target (.ipc (.limit .totalCells))) := by
  simp only [convert, V2SplitFixed.Examples.original.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A short record cap precludes success, regardless of the other target limits. -/
theorem message_caps (o : Stream.Limits)
    (short : o.arrow.ipc.metadataBytes < 152 ∨ o.arrow.ipc.bodyBytes < 24) (b : KBytes) :
    convert limits o sourceSchema (source false) ≠ .ok b :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Fixture.message_caps o short b

/-- Synthetic footer cuts for this schema. Each empty group adds 160 bytes. -/
theorem empty_sizes :
    streamBytes sourceSchema [] = 144 ∧ streamBytes sourceSchema [0] = 304 ∧
      streamBytes sourceSchema [0, 0] = 464 := by
  decide +kernel

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Examples
