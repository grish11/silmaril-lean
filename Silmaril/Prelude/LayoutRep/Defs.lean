module

public import Silmaril.Prelude.Layout.Defs

/-! # Byte images indexed by geometry

A model can admit many images for one value. Its mask certifies that unmarked
bytes can vary freely. A consumer relying on marked bytes actually mattering
must also require `Model.Precise`. Geometry alone supplies neither fact.
-/

@[expose] public section

namespace Silmaril

universe u v w
variable {A : Type w} {T : Type u} {U : Type v}

/-- A value isomorphism. Storage geometry and byte representations may change. -/
class LayoutIso (T : Type u) (U : Type v) where
  toFun : T → U
  invFun : U → T
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace LayoutRep

/-- Only in-range entries of the mask are observed. -/
def Agree (mask : Nat → Bool) (a b : ByteArray) : Prop :=
  ∀ i, i < a.size → mask i = true → a.data[i]? = b.data[i]?

/-- The geometry can depend on the value. Even for fixed geometry, the
mask may depend on the active variant and its payload. -/
structure Model (T : Type u) (geometry : T → Layout) where
  valid : T → ByteArray → Prop
  mask : T → Nat → Bool
  nonempty : ∀ x, ∃ b, valid x b
  size_eq : ∀ {x b}, valid x b → b.size = (geometry x).size
  padding_irrel : ∀ {x a b}, valid x a → b.size = a.size → Agree (mask x) a b → valid x b

abbrev Fixed (T : Type u) (l : Layout) := Model T (fun _ => l)

variable {g : T → Layout}

/-- Executable choice of a valid image, without a uniqueness or decoding law. -/
class Selector (M : Model T g) where
  encode : T → ByteArray
  mem : ∀ x, M.valid x (encode x)

namespace Model

variable (M : Model T g)

def meaningful (x : T) (i : Nat) : Bool := i < (g x).size && M.mask x i
def padding (x : T) (i : Nat) : Bool := i < (g x).size && !M.mask x i

/-- Changing only this byte can invalidate an image. -/
def Essential (x : T) (i : Nat) : Prop :=
  ∃ a b, M.valid x a ∧ b.size = a.size ∧
    (∀ j, j ≠ i → a.data[j]? = b.data[j]?) ∧ ¬ M.valid x b

/-- Rules out conservative over-approximation of the meaningful bytes. -/
def Precise : Prop := ∀ x i, M.meaningful x i = true → M.Essential x i

/-- Every byte matters, including bytes inside nested fields. -/
def NoPadding : Prop := M.Precise ∧ ∀ x i, i < (g x).size → M.mask x i = true

/-- Reuse a model on a wrapper or a subset. No injectivity is needed. -/
def comap (f : U → T) : Model U (fun x => g (f x)) where
  valid x := M.valid (f x)
  mask x := M.mask (f x)
  nonempty x := M.nonempty (f x)
  size_eq := M.size_eq
  padding_irrel := M.padding_irrel

/-- Reindex only after verifying the whole geometry, including alignment. -/
def reindex {h : T → Layout} (eq : ∀ x, g x = h x) : Model T h where
  valid := M.valid
  mask := M.mask
  nonempty := M.nonempty
  size_eq hx := (M.size_eq hx).trans (congrArg (·.size) (eq _))
  padding_irrel := M.padding_irrel

end Model

@[instance_reducible] def Selector.comap {M : Model T g} (s : Selector M) (f : U → T) : Selector (M.comap f) :=
  ⟨s.encode ∘ f, fun x => s.mem (f x)⟩

@[instance_reducible] def Selector.reindex {M : Model T g} (s : Selector M) {h : T → Layout} (eq : ∀ x, g x = h x) :
    Selector (M.reindex eq) := ⟨s.encode, s.mem⟩

end LayoutRep

class HasLayoutRep (T : Type u) [HasLayout T] where
  model : LayoutRep.Fixed T (layoutOf T)

class HasLayoutRepIn (abi : A) (T : Type u) [HasLayoutIn abi T] where
  model : LayoutRep.Fixed T (layoutIn abi T)

class HasDynamicLayoutRep (T : Type u) [LayoutLike T] where
  model : LayoutRep.Model T LayoutLike.layout

abbrev layoutRep (T : Type u) [HasLayout T] [HasLayoutRep T] := HasLayoutRep.model (T := T)
abbrev layoutRepIn (abi : A) (T : Type u) [HasLayoutIn abi T] [HasLayoutRepIn abi T] :=
  HasLayoutRepIn.model (abi := abi) (T := T)

structure PlatformLayout (abi : A) (T : Type u) where
  value : T

namespace PlatformLayout

variable {abi : A}

instance : LayoutIso (PlatformLayout abi T) T := ⟨value, mk, fun _ => rfl, fun _ => rfl⟩
instance [HasLayoutIn abi T] : HasLayout (PlatformLayout abi T) := ⟨layoutIn abi T⟩
instance [HasPartialLayoutIn abi T] : HasPartialLayout (PlatformLayout abi T) :=
  ⟨partialLayoutIn abi T⟩
instance [HasLayoutIn abi T] [HasLayoutRepIn abi T] : HasLayoutRep (PlatformLayout abi T) :=
  ⟨(layoutRepIn abi T).comap value⟩
instance [HasLayoutIn abi T] [HasLayoutRepIn abi T] [s : LayoutRep.Selector (layoutRepIn abi T)] :
    LayoutRep.Selector (layoutRep (PlatformLayout abi T)) := s.comap value

end PlatformLayout

/-- A distinguished representation with no padding, at any positive alignment. -/
class HasPackedLayout (T : Type u) where
  layout : Layout
  model : LayoutRep.Fixed T layout
  noPadding : model.NoPadding

/-- The default and distinguished representations agree on geometry and
all valid images. The default mask must also account for every byte. -/
class IsPacked (T : Type u) [HasLayout T] [HasLayoutRep T] [HasPackedLayout T] : Prop where
  layout_eq : layoutOf T = HasPackedLayout.layout T
  valid_iff : ∀ x b, (layoutRep T).valid x b ↔ (HasPackedLayout.model (T := T)).valid x b

structure Packed (T : Type u) where
  value : T

namespace Packed

instance : LayoutIso (Packed T) T := ⟨value, mk, fun _ => rfl, fun _ => rfl⟩
instance [HasPackedLayout T] : HasLayout (Packed T) := ⟨HasPackedLayout.layout T⟩
instance [HasPackedLayout T] : HasLayoutRep (Packed T) :=
  ⟨(HasPackedLayout.model (T := T)).comap value⟩
instance [HasPackedLayout T] [s : LayoutRep.Selector (HasPackedLayout.model (T := T))] :
    LayoutRep.Selector (layoutRep (Packed T)) := s.comap value

end Packed
end Silmaril
