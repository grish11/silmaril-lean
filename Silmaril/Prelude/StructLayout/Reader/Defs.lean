module

public import Silmaril.Prelude.StructLayout.Projection.Defs

/-! # Optional reconstruction of a state

Getters need not cover the state. A reader must supply a left inverse as
well as lossless decoders for the chosen representations of its fields.
-/

@[expose] public section

namespace Silmaril.StructLayout

variable {S : Type} {m : Mode} {L : Schema S m}

structure Reader (L : Schema S m) where
  decoder : (i : L.Index) → Blob.Decoder (L.field i).codec
  build? : ((i : L.Index) → Option (L.field i).Ty) → Option S
  roundtrip : ∀ s, build? (fun i => some ((L.field i).get s)) = some s

/-- Require the entire extent. No validation of padding or framing is implied.
A dynamic layout needs an externally supplied geometry input. -/
def Reader.decode? (R : Reader L) (x : m.Input S) (b : ByteArray) : Option S :=
  if b.size = (L.planAt x).endOffset L.tailPad then
    R.build? fun i => (Blob.segment? (L.row x i).span b).bind (R.decoder i).decode?
  else none

end Silmaril.StructLayout
