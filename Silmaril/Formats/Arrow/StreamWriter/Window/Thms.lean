module

public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
public import Silmaril.Formats.Arrow.Framing.Defs
import Silmaril.Proofs.Formats.Arrow.StreamWriter.Transport

/-! Transport bounded IPC slices and aligned framing reads into a larger byte tree. -/

public section

namespace Silmaril.Formats.Arrow.StreamWriter.Window

variable {part whole : KBytes} {start : Nat}

theorem slice (w : Window part whole start) (offset width : Nat) (within : offset + width ≤ part.len) :
    whole.slice (start + offset) width = part.slice offset width :=
  Proofs.Formats.Arrow.StreamWriter.Window.slice w offset width within

theorem readEnvelope_at (w : Window part whole start) (aligned : start % 8 = 0) {limits : Limits} {envelope : Envelope}
    (wf : part.wf = true) (read : readEnvelope limits part 0 = .ok envelope) :
    readEnvelope limits whole start = .ok envelope :=
  Proofs.Formats.Arrow.StreamWriter.Window.readEnvelope_at w aligned wf read

theorem readBody_at (w : Window part whole start) (aligned : start % 8 = 0) {limits : Limits} {offset size : Nat} {body : KBytes}
    (read : readBody limits part offset size = .ok body) :
    readBody limits whole (start + offset) size = .ok body :=
  Proofs.Formats.Arrow.StreamWriter.Window.readBody_at w aligned read

end Silmaril.Formats.Arrow.StreamWriter.Window
