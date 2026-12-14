module

public import Silmaril.Formats.Cbor.Interpret.Thms
public import Silmaril.Formats.Cbor.Drisl.Thms

/-! # Intersecting the full CBOR interpretation with a profile language -/

namespace Silmaril.Proofs.Formats.Blob

open Silmaril.Formats.Cbor

/-- Membership certifies an encoding, but initially of a possibly different tree.
The event roundtrip and unique interpretation identify it with the requested tree. -/
public theorem profile_iff (p : Drisl.Profile) (w : List UInt8) (v : Value) :
    HasValue w v ∧ w ∈ Drisl.language p ↔ Drisl.ok p v = true ∧ w = v.encode := by
  constructor
  · rintro ⟨h, u, hu, rfl⟩
    have e := h.unique (hasValue_encode u (Drisl.encodable_of_ok u hu))
    subst v
    exact ⟨hu, rfl⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨hasValue_encode v (Drisl.encodable_of_ok v hv), v, hv, rfl⟩

end Silmaril.Proofs.Formats.Blob
