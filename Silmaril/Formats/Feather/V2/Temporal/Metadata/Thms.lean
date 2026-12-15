module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Readback

/-! Sufficient byte-level conditions for all three metadata parses used by
the mixed temporal file relation. These laws preserve the existing file
witness and do not require a top-level temporal file reader. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata

open Arrow

/-- Exact normalized fields, including default SECOND and optional zone. -/
theorem read_schema {limits : Limits} {s : KBytes} {schema : SchemaReader.Schema}
    (w : SchemaMessage limits s schema) :
    SchemaReader.readMessage limits s = .ok schema :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.read_schema w

/-- The duplicate schema and every signed, nonnegative Block in order. -/
theorem read_footer {limits : Limits} {s : KBytes} {footer : SchemaReader.FileFooter}
    (w : FooterAt limits s footer) :
    SchemaReader.readFileFooter limits s = .ok footer :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.read_footer w

/-- Exact member counts, ordered node and buffer vectors and body length. -/
theorem read_record {limits : Limits} {s : KBytes} {record : RecordBatch} {length : Nat}
    (w : BatchAt limits s record length) :
    readMessage limits s = .ok ⟨.recordBatch record, length⟩ :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.read_record w

/-- Use existing WholeWire consumers with the identical footer, block index
and embedded schema extent. No metadata parser result is a premise. -/
theorem whole {limits : ObservationLimits} {input : KBytes} {table : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input table) :
    ∃ old : WholeWire limits input table,
      old.span = w.span ∧ old.footer = w.footer ∧ old.schemaSize = w.schemaSize :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.whole w

/-- Native reads on the original file stop at the pre-footer marker. -/
theorem reads {limits : ObservationLimits} {input : KBytes} {table : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input table) :
    Rel limits input table ∧ Reads limits input table.fields w.span.start 0 (16 + w.schemaSize)
      w.footer.blocks table.batches :=
  Proofs.Formats.Feather.V2.Temporal.Metadata.reads w

end Silmaril.Formats.Feather.V2.Temporal.Metadata
