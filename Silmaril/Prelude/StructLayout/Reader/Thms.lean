module

public import Silmaril.Prelude.StructLayout.Reader.Defs
public import Silmaril.Prelude.StructLayout.Recovery.Thms
import Silmaril.Proofs.Prelude.StructLayout.Reader

/-! # Reconstruction when the field tuple determines the state -/

@[expose] public section

namespace Silmaril.StructLayout.Reader

variable {S : Type} {m : Mode} {L : Schema S m} (R : Reader L)
variable {x : m.Input S} {s : S} {b : ByteArray}

/-- The geometry may come from a different state with the same plan. -/
theorem decode_encode (hx : L.planAt x = L.planFor s) :
    R.decode? x (L.encode s) = some s :=
  Proofs.Prelude.StructLayout.decode R hx (L.encode_size s)
    (fun i => (L.encode_spec s).2.1 _ _ (L.row_mem _ i))

/-- Arbitrary outer padding is harmless when each field has a unique image. -/
theorem decode_valid (hx : L.planAt x = L.planFor s)
    (h : L.Valid s (Blob.ofBytes b)) (hd : L.UniqueFields s) :
    R.decode? x b = some s :=
  Proofs.Prelude.StructLayout.decode_valid R hx h hd

/-- The static geometry needs no side information. -/
@[instance_reducible] def toDecoder {L : Static S} (R : Reader L) :
    Blob.Decoder ⟨L.encode⟩ :=
  ⟨R.decode? (), fun _ => R.decode_encode rfl⟩

end Silmaril.StructLayout.Reader
