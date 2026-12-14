module

public import Silmaril.Formats.Cbor.Interpret.Defs
import Silmaril.Proofs.Formats.Cbor.Interpret.Basic

/-! # Coverage, interpretation, and boundaries of complete CBOR items -/

@[expose] public section

namespace Silmaril.Formats.Cbor

theorem exists_hasValue_iff (w : List UInt8) : (∃ v, HasValue w v) ↔ w ∈ wellFormed :=
  ⟨fun ⟨_, h⟩ => h.1, Silmaril.Proofs.Formats.Cbor.Interpret.exists_value⟩

theorem HasValue.unique {w v u} (h : HasValue w v) (k : HasValue w u) : v = u := by
  simpa using h.2.symm.trans k.2

theorem hasValue_encode (v : Value) (h : v.Encodable) : HasValue v.encode v :=
  Silmaril.Proofs.Formats.Cbor.Interpret.hasValue_encode v h

/-- Any two complete first items of a stream occupy the same prefix. -/
theorem Item.prefix_unique {x y r t : List UInt8} (hx : Item x) (hy : Item y)
    (eq : x ++ r = y ++ t) : x = y ∧ r = t :=
  Silmaril.Proofs.Formats.Cbor.Interpret.item_prefix hx hy eq

end Silmaril.Formats.Cbor
