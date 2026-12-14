module

public import Silmaril.Prelude.Image.Defs

/-! # Composition of selected image relations -/

@[expose] public section

namespace Silmaril.Image

universe u v w

/-- Interpret a carrier through an intermediate value. Neither leg need be
total, single-valued or injective. This construction is opt-in. -/
@[instance_reducible] def comp (W : Type w) (R : Type v) (H : Type u)
    [Image W R] [Image R H] : Image W H :=
  ⟨fun h b => ∃ r : R, IsImage h r ∧ IsImage r b⟩

/-- Certify an existing interpretation without installing a competing instance. -/
class Composes (W : Type w) (R : Type v) (H : Type u)
    [Image W R] [Image R H] [Image W H] : Prop where
  commutes : ∀ (h : H) (b : W), IsImage h b ↔ ∃ r : R, IsImage h r ∧ IsImage r b

end Silmaril.Image
