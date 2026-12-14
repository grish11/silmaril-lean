module

public import Init.Data.List.Basic

/-! # Byte layout of type codes for a chosen ABI profile

The profile is a value. Sizes may be zero. Natural alignment is positive
and need not be a power of two. No value representation is specified here.
-/

@[expose] public section

namespace Silmaril.ABI

universe u v w z
variable {A : Type u} {B : Type w} {τ : Type v} {σ : Type z}

class HasSize (abi : A) (τ : Type v) where
  size : τ → Nat

class Aligned (abi : A) (τ : Type v) extends HasSize abi τ where
  alignment : τ → Nat
  positive : ∀ t, 0 < alignment t

abbrev size (abi : A) [HasSize abi τ] (t : τ) : Nat := HasSize.size (abi := abi) t
abbrev alignment (abi : A) [Aligned abi τ] (t : τ) : Nat := Aligned.alignment (abi := abi) t

theorem alignment_pos (abi : A) [Aligned abi τ] (t : τ) : 0 < alignment abi t :=
  Aligned.positive (abi := abi) t

/-- Size in bytes followed by alignment in bytes. -/
def layout (abi : A) [Aligned abi τ] (t : τ) : Nat × Nat := (size abi t, alignment abi t)

/-- A size function can itself serve as the dense layout profile. -/
instance (f : τ → Nat) : HasSize f τ := ⟨f⟩

/-- A pair-valued function with evidence that every alignment is admissible. -/
structure LayoutFn (τ : Type v) where
  apply : τ → Nat × Nat
  positive : ∀ t, 0 < (apply t).2

instance (f : LayoutFn τ) : Aligned f τ where
  size t := (f.apply t).1
  alignment t := (f.apply t).2
  positive := f.positive

/-- Compare observations across possibly different profiles and type codes. -/
abbrev SameSize (a : A) [HasSize a τ] (x : τ) (b : B) [HasSize b σ] (y : σ) : Prop :=
  size a x = size b y

abbrev SameAlignment (a : A) [Aligned a τ] (x : τ) (b : B) [Aligned b σ] (y : σ) : Prop :=
  alignment a x = alignment b y

/-- A layout pun asserts only size and alignment equality. -/
abbrev SameLayout (a : A) [Aligned a τ] (x : τ) (b : B) [Aligned b σ] (y : σ) : Prop :=
  layout a x = layout b y

/-- A code translation can preserve layout observations without preserving values. -/
class PreservesSize (a : A) (b : B) (f : τ → σ) [HasSize a τ] [HasSize b σ] : Prop where
  sameSize : ∀ x, SameSize a x b (f x)

class PreservesAlignment (a : A) (b : B) (f : τ → σ) [Aligned a τ] [Aligned b σ] : Prop where
  sameAlignment : ∀ x, SameAlignment a x b (f x)

class PreservesLayout (a : A) (b : B) (f : τ → σ) [Aligned a τ] [Aligned b σ] : Prop
    extends PreservesSize a b f, PreservesAlignment a b f

end Silmaril.ABI
