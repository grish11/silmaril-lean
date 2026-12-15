module

public import Silmaril.Formats.Arrow.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Writer.Assembly
import Silmaril.Proofs.Formats.Arrow.Writer.Buffers
import Silmaril.Formats.Arrow.Layout.Thms

public section

namespace Silmaril.Formats.Arrow.Writer

/-- The byte sequence of the little-endian words is independent of tree packing. -/
theorem emitWords_bytes (width : Nat) (words : List Nat) :
    (emitWords width words).toList = words.flatMap (KBytes.unpack width) :=
  Proofs.Formats.Arrow.Writer.emitWords_bytes width words

/-- Every packed descriptor is aligned, in bounds and ordered after its predecessor. -/
theorem packBuffers_fits (pieces : List KBytes) :
    BuffersFit (packBuffers 0 pieces).2.len 0 (packBuffers 0 pieces).1 := by
  simpa only [Nat.zero_add] using Proofs.Formats.Arrow.Writer.packBuffers_fits 0 pieces rfl

/-- Recover the primitive column observations from the packed descriptor windows,
including when the body is a slice of a larger stream. -/
theorem packedColumns {body : KBytes} {columns : List NamedColumn} {descriptors : List Buffer}
    (wf : body.wf = true) (ordered : BuffersFit body.len 0 descriptors)
    (small : ∀ c ∈ columns, c.values.OffsetFits)
    (packed : PackedWire body.toList 0 (columns.flatMap fun c => c.values.emit) descriptors) :
    Body.ColumnsWire body (columns.map NamedColumn.field) (columns.map NamedColumn.node)
      descriptors (columns.map fun c => c.values.observe) :=
  Proofs.Formats.Arrow.Writer.packedColumns body 0 columns descriptors wf
    (fun _ h => (ordered.mem_fits h).2.2) small packed

end Silmaril.Formats.Arrow.Writer
