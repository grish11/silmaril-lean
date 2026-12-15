module

public import Silmaril.Prelude.Pun.Padding.Defs
import Silmaril.Proofs.Prelude.Pun.Padding.Zeros

/-! # Capturing and zeroing padding -/

public section
namespace Silmaril.Pun
open LayoutRep

variable {S T : Type _} {gs : S → Layout} {gt : T → Layout}
variable {s : Model S gs} {t : Model T gt} {x : S} {y : T} {b : ByteArray}

theorem WithPadding.capture_valid (h : s.valid x b) :
    (WithPadding.model s).valid (WithPadding.capture x b h) b :=
  ⟨h, fun i => Array.getElem?_eq_getElem (Nat.lt_of_lt_of_eq i.property.1 (s.size_eq h).symm)⟩

/-- Even if the original mask was imprecise, every stored padding byte is essential. -/
theorem WithPadding.essential (p : WithPadding s) (i : Slot s p.value) :
    (WithPadding.model s).Essential p i :=
  (WithPadding.model s).essential_of_unique_at i.property.1
    (fun _ _ ha hb => (ha.2 i).trans (hb.2 i).symm)

theorem WithZeros.essential (p : WithZeros s) (i : Slot s p.value) :
    (WithZeros.model s).Essential p i :=
  p.toWithPadding.essential i

theorem WithZeros.clear_mem (h : s.valid x b) :
    (WithZeros.model s).valid (.of x) (clear (s.mask x) b) := by
  refine ⟨clear_valid h, fun (i : Slot s x) => ?_⟩
  rw [clear, fill_at _ _ _ ((s.size_eq h).symm ▸ i.property.1), i.property.2]
  rfl

theorem WithZeros.clear_eq {p : WithZeros s} (h : (WithZeros.model s).valid p b) :
    clear (s.mask p.value) b = b :=
  Proofs.Prelude.Pun.Padding.clear_eq h

/-- Pre-clearing the source is exactly a common image with its zeroized form. -/
theorem zeroizing_iff :
    Zeroizing s t x y ↔ Pun (WithZeros.model s) t (.of x) y := by
  constructor
  · exact fun ⟨b, hs, ht⟩ => ⟨_, WithZeros.clear_mem hs, ht⟩
  · exact fun ⟨b, hs, ht⟩ => ⟨b, hs.1, (WithZeros.clear_eq hs).symm ▸ ht⟩

/-- Requiring target padding already zero in the shared image reverses the test. -/
theorem zeroized_target_iff :
    Pun s (WithZeros.model t) x (.of y) ↔ Zeroizing t s y x :=
  ⟨fun h => zeroizing_iff.mpr h.symm, fun h => (zeroizing_iff.mp h).symm⟩

/-- After a pun, write an output with zero target padding. This output may no
longer represent the source. -/
theorem write_zeroized (h : Pun s t x y) :
    ∃ b, s.valid x b ∧ t.valid y b ∧ (WithZeros.model t).valid (.of y) (clear (t.mask y) b) :=
  let ⟨b, hs, ht⟩ := h
  ⟨b, hs, ht, WithZeros.clear_mem ht⟩

/-- Every common witness gives explicit, matching padding fields on both sides. -/
theorem capture (h : Pun s t x y) :
    ∃ (p : WithPadding s) (q : WithPadding t), p.value = x ∧ q.value = y ∧
      Conservative (WithPadding.model s) (WithPadding.model t) p q :=
  let ⟨b, hs, ht⟩ := h
  ⟨.capture x b hs, .capture y b ht, rfl, rfl,
    ⟨b, WithPadding.capture_valid hs, WithPadding.capture_valid ht⟩, fun _ _ => rfl⟩

end Silmaril.Pun
