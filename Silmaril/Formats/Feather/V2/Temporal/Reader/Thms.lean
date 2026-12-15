module

public import Silmaril.Formats.Feather.V2.Temporal.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Reader.Readback
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Reader.Sound

/-! The opt-in reader is complete for the independent byte-level profile.
The converse recovers framing, binding, ordered assignments, validity bits,
signed words and ordinary cells. It retains the three delimited metadata
parser equations of WholeWire. Inverting those equations into independent
FlatBuffers table witnesses is a separate obligation. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Reader

open Arrow

/-- Consume the indexed records of a native trace at the given cumulative row count. -/
theorem readBlocks_complete {limits : ObservationLimits} {input : KBytes}
    {fields : List MixedFlat.Timestamp.Field} {start prior cursor : Nat}
    {index : List FileBlock} {batches : List MixedFlat.Timestamp.Batch}
    (h : Reads limits input fields start prior cursor index batches)
    (layout : FileReader.BlocksFit start cursor index)
    (ws : List.Forall₂ (fun b t => Nonempty (RecordWire limits.ipc input fields b t)) index batches)
    (i : Nat) : readBlocks limits input fields i prior index = .ok batches :=
  Proofs.Formats.Feather.V2.Temporal.Reader.blocks h layout ws i

/-- Recover the exact ordinary or timestamp binding, including the zone. -/
theorem bindField_sound {f : SchemaReader.Field} {g : MixedFlat.Timestamp.Field} {i : Nat}
    (h : MixedFlat.Timestamp.bindField f i = .ok g) : FieldWire f g :=
  Proofs.Formats.Feather.V2.Temporal.Reader.binding h

/-- Recover independent column and slot witnesses in descriptor order. -/
theorem readColumns_sound {l : Limits} {s : KBytes} {fs : List MixedFlat.Timestamp.Field} {rows : Nat}
    {gs : List (MixedFlat.Group rows)} {cs : List MixedFlat.Timestamp.Column} {i : Nat}
    (h : MixedFlat.Timestamp.readColumns l s i fs gs = .ok cs) : ColumnsWire s fs gs cs :=
  Proofs.Formats.Feather.V2.Temporal.Reader.columns h

/-- Recover the ordered record witnesses and cumulative row and cell bounds. -/
theorem readBlocks_sound {l : ObservationLimits} {input : KBytes} {fields : List MixedFlat.Timestamp.Field}
    {index prior : Nat} {bs : List FileBlock} {xs : List MixedFlat.Timestamp.Batch}
    (wf : input.wf = true) (rows : prior ≤ l.totalRows) (cells : fields.length * prior ≤ l.totalCells)
    (h : readBlocks l input fields index prior bs = .ok xs) :
    List.Forall₂ (fun b x => Nonempty (RecordWire l.ipc input fields b x)) bs xs ∧
      prior + (xs.map MixedFlat.Timestamp.Batch.rowCount).sum ≤ l.totalRows ∧
      fields.length * (prior + (xs.map MixedFlat.Timestamp.Batch.rowCount).sum) ≤ l.totalCells :=
  Proofs.Formats.Feather.V2.Temporal.Reader.records wf rows cells h

/-- Exact readback of every indexed batch, including empty records. -/
theorem of_wire {limits : ObservationLimits} {input : KBytes} {t : MixedFlat.Timestamp.Stream}
    (w : WholeWire limits input t) : read limits input = .ok t :=
  Proofs.Formats.Feather.V2.Temporal.Reader.of_wire w

/-- No metadata parser, block decoder or file reader success premise. -/
theorem complete {limits : ObservationLimits} {input : KBytes} {t : MixedFlat.Timestamp.Stream}
    (w : Metadata.FileAt limits input t) : read limits input = .ok t := by
  obtain ⟨old, _⟩ := Metadata.whole w
  exact of_wire old

/-- Successful execution determines a structurally witnessed mixed file. -/
theorem sound {limits : ObservationLimits} {input : KBytes} {t : MixedFlat.Timestamp.Stream}
    (h : read limits input = .ok t) : Rel limits input t :=
  Proofs.Formats.Feather.V2.Temporal.Reader.sound h

/-- Equivalence for the original relation with delimited metadata parses. -/
theorem read_iff {limits : ObservationLimits} {input : KBytes} {t : MixedFlat.Timestamp.Stream} :
    read limits input = .ok t ↔ Rel limits input t :=
  ⟨sound, fun ⟨w⟩ => of_wire w⟩

end Silmaril.Formats.Feather.V2.Temporal.Reader
