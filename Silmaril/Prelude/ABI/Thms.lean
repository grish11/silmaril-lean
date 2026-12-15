module

public import Silmaril.Prelude.ABI.Defs

/-! # Agreement of layouts across profiles and codes -/

public section

namespace Silmaril.ABI

universe u v w z
variable {A : Type u} {B : Type w} {τ : Type v} {σ : Type z}

@[simp] theorem layout_apply (f : LayoutFn τ) (x : τ) : layout f x = f.apply x := rfl

variable {a : A} {b : B} [Aligned a τ] [Aligned b σ] {x : τ} {y : σ}

theorem sameLayout_iff : SameLayout a x b y ↔ SameSize a x b y ∧ SameAlignment a x b y := by
  simp [SameLayout, layout, SameSize, SameAlignment]

theorem PreservesLayout.sameLayout (f : τ → σ) [PreservesLayout a b f] (x : τ) :
    SameLayout a x b (f x) :=
  sameLayout_iff.mpr ⟨PreservesSize.sameSize x, PreservesAlignment.sameAlignment x⟩

theorem PreservesLayout.of_sameLayout {f : τ → σ} (h : ∀ x, SameLayout a x b (f x)) :
    PreservesLayout a b f where
  sameSize x := (sameLayout_iff.mp (h x)).1
  sameAlignment x := (sameLayout_iff.mp (h x)).2

end Silmaril.ABI
