module

public import Init.Core

/-! # Values represented by a state

A carrier can have several interpretations, indexed by the value type. Each interpretation
is one curried relation. A canonical evaluator must certify that very relation.
-/

@[expose] public section

namespace Silmaril

universe u v w

/-- The possible values of a state. The relation can be empty or multivalued. -/
class Image (Val : Type v) (State : Type u) where
  IsImage : State → Val → Prop

export Image (IsImage)

/-- An evaluator for the selected image relation. The proof is erased at runtime. -/
class Canon (Val : Type v) (State : Type u) [Image Val State] where
  value : State → Val
  spec : ∀ s v, IsImage s v ↔ v = value s

variable {S : Type u} {V : Type v} {T : Type w}

/-- Register this graph and then `Canon.ofFn f` for a computed interpretation. -/
@[instance_reducible] def Image.ofFn (f : S → V) : Image V S := ⟨fun s v => v = f s⟩

@[instance_reducible] def Canon.ofFn (f : S → V) : @Canon V S (Image.ofFn f) :=
  @Canon.mk V S (Image.ofFn f) f (fun _ _ => Iff.rfl)

/-- Explicit value type for carriers with several interpretations. -/
abbrev canon (V : Type v) [Image V S] [Canon V S] (s : S) : V := Canon.value s

class HasImage (V : Type v) [Image V S] (s : S) : Prop where
  exists_image : ∃ v : V, IsImage s v

/-- At most one value. In particular, an empty image is atomic. -/
class IsAtom (V : Type v) [Image V S] (s : S) : Prop where
  unique : ∀ {v w : V}, IsImage s v → IsImage s w → v = w

class IsCanon (V : Type v) [Image V S] (s : S) : Prop
    extends HasImage V s, IsAtom V s

/-- The singleton image with specified member `v`. -/
class CanonImage [Image V S] (s : S) (v : V) : Prop where
  mem : IsImage s v
  only : ∀ {w : V}, IsImage s w → w = v

section
variable [Image V S] {a : S} {v : V}

theorem CanonImage.iff_eq (h : CanonImage a v) (w : V) : IsImage a w ↔ w = v :=
  ⟨h.only, fun e => e.symm ▸ h.mem⟩

theorem CanonImage.isCanon (h : CanonImage a v) : IsCanon V a :=
  { exists_image := ⟨v, h.mem⟩, unique := fun x y => (h.only x).trans (h.only y).symm }

instance Canon.image [Canon V S] (s : S) : CanonImage s (canon V s) :=
  ⟨(Canon.spec s _).2 rfl, fun h => (Canon.spec s _).1 h⟩

instance [Canon V S] (s : S) : IsCanon V s := (Canon.image (V := V) s).isCanon

end

/-- Pointwise equality of value sets across possibly different carriers. -/
def ImageEq (V : Type v) [Image V S] [Image V T] (a : S) (b : T) : Prop :=
  ∀ v : V, IsImage a v ↔ IsImage b v

/-- Equality of singleton value sets. -/
def ValEq (V : Type v) [Image V S] [Image V T] (a : S) (b : T) : Prop :=
  IsCanon V a ∧ IsCanon V b ∧ ImageEq V a b

/-- Restriction to a domain, e.g. `HasImage V` or `IsCanon V`. -/
def ImageEqOn (V : Type v) [Image V S] (D : S → Prop) (a b : S) : Prop :=
  D a ∧ D b ∧ ImageEq V a b

namespace Image

/-- Equivalent states in the domain have the same images. -/
class Respects (V : Type v) (S : Type u) [Image V S] [Setoid S]
    (D : S → Prop := fun _ => True) : Prop where
  respects : ∀ {a b}, D a → D b → a ≈ b → ImageEq V a b

/-- Equal image sets in the domain imply equivalent states. -/
class Reflects (V : Type v) (S : Type u) [Image V S] [Setoid S]
    (D : S → Prop := fun _ => True) : Prop where
  reflects : ∀ {a b}, D a → D b → ImageEq V a b → a ≈ b

class Agrees (V : Type v) (S : Type u) [Image V S] [Setoid S]
    (D : S → Prop := fun _ => True) : Prop extends Respects V S D, Reflects V S D

end Image
end Silmaril
