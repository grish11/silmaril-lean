module

import Silmaril.Formats.Feather.V2.Temporal.Time.Reader.Defs

/-! Time defaults and signed physical boundaries at all four units. -/

namespace Silmaril.Formats.Feather.V2.Temporal.Time

example : normalize none none = .ok .millisecond := rfl
example : normalize (some 0) none = .ok .second := rfl
example : normalize (some 2) none = .error (.malformed .flatbuffer) := rfl
example : normalize none (some 64) = .error (.malformed .flatbuffer) := rfl

private def tick (u : TimeUnit) (word : Nat) (present : Bool) :=
  readSlot u (.leaf 1 (if present then 1 else 0)) (.leaf (byteWidth u) word) 0

example (u : TimeUnit) : tick u 0 true = .ok (some 0) ∧
    tick u (unitsPerDay u - 1).toNat true = .ok (some (unitsPerDay u - 1)) ∧
    tick u (unitsPerDay u).toNat true = .error (.outOfDay 0 (unitsPerDay u)) := by
  cases u <;> exact ⟨rfl, rfl, rfl⟩

example (u : TimeUnit) :
    let word := 2 ^ (8 * byteWidth u) - 1
    tick u word true = .error (.outOfDay 0 (-1)) ∧ tick u word false = .ok none := by
  cases u <;> exact ⟨rfl, rfl⟩

end Silmaril.Formats.Feather.V2.Temporal.Time
