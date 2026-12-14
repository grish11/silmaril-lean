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
