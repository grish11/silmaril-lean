module

public import Silmaril.Prelude.TypeFamily.Defs
public import Silmaril.Prelude.LayoutRep.Defs
public import Silmaril.Prelude.Blob.Set.Defs

/-! # Realizing a family and selecting bytes -/

@[expose] public section
namespace Silmaril.TypeFamily

universe i u a
variable {ι : Type i} {A : Type a} {T : Type u}

/-- Geometry and relational image are packaged together. -/
structure Fixed (T : Type u) where
  layout : Layout
  model : LayoutRep.Fixed T layout

structure Dynamic (T : Type u) where
  geometry : T → Layout
  model : LayoutRep.Model T geometry

abbrev Fixed.dynamic (m : Fixed T) : Dynamic T := ⟨fun _ => m.layout, m.model⟩

abbrev Fixed.ofType (T : Type u) [HasLayout T] [HasLayoutRep T] : Fixed T :=
  ⟨layoutOf T, layoutRep T⟩

abbrev Fixed.inABI (abi : A) (T : Type u) [HasLayoutIn abi T] [HasLayoutRepIn abi T] : Fixed T :=
  ⟨layoutIn abi T, layoutRepIn abi T⟩

abbrev Dynamic.ofType (T : Type u) [LayoutLike T] [HasDynamicLayoutRep T] : Dynamic T :=
  ⟨LayoutLike.layout, HasDynamicLayoutRep.model⟩

variable (F : TypeFamily.{u+1} ι)

abbrev fixed [∀ k, HasLayout (F.El k)] [∀ k, HasLayoutRep (F.El k)] (k : ι) : Fixed (F.El k) :=
  Fixed.ofType (F.El k)

abbrev fixedIn (abi : A) (k : ι) [HasLayoutIn abi (F.El k)] [HasLayoutRepIn abi (F.El k)] :
    Fixed (F.El k) := Fixed.inABI abi (F.El k)

abbrev dynamic [∀ k, LayoutLike (F.El k)] [∀ k, HasDynamicLayoutRep (F.El k)]
    (k : ι) : Dynamic (F.El k) := Dynamic.ofType (F.El k)

/-- An externally indexed value. The index chooses the interpretation and
is never written into the payload. -/
structure Value (F : TypeFamily.{u+1} ι) where
  fst : ι
  snd : F.El fst

variable (m : ∀ k, Dynamic (F.El k))

/-- Lift a family of models to a value-dependent model on the disjoint sum. -/
def lift : Dynamic F.Value where
  geometry x := (m x.1).geometry x.2
  model := {
    valid x := (m x.1).model.valid x.2
    mask x := (m x.1).model.mask x.2
    nonempty x := (m x.1).model.nonempty x.2
    size_eq {x} := (m x.1).model.size_eq
    padding_irrel {x} := (m x.1).model.padding_irrel }

/-- Lifting retains any over-approximation in the selected mask. -/
theorem lift_precise_iff : (F.lift m).model.Precise ↔ ∀ k, (m k).model.Precise :=
  ⟨fun h k x => h ⟨k, x⟩, fun h x => h x.1 x.2⟩

theorem lift_noPadding_iff : (F.lift m).model.NoPadding ↔ ∀ k, (m k).model.NoPadding :=
  ⟨fun h k => ⟨(F.lift_precise_iff m).mp h.1 k, fun x => h.2 ⟨k, x⟩⟩,
    fun h => ⟨(F.lift_precise_iff m).mpr (fun k => (h k).1), fun x => (h x.1).2 x.2⟩⟩

@[instance_reducible] def liftSelector (s : ∀ k, LayoutRep.Selector (m k).model) :
    LayoutRep.Selector (F.lift m).model :=
  ⟨fun x => (s x.1).encode x.2, fun x => (s x.1).mem x.2⟩

instance [s : ∀ k, LayoutRep.Selector (m k).model] : LayoutRep.Selector (F.lift m).model :=
  F.liftSelector m s

namespace Value

variable [∀ k, LayoutLike (F.El k)]

instance : LayoutLike F.Value := ⟨fun x => LayoutLike.layout x.snd⟩

variable [∀ k, HasDynamicLayoutRep (F.El k)]

instance : HasDynamicLayoutRep F.Value := ⟨(F.lift F.dynamic).model⟩

instance [s : ∀ k, LayoutRep.Selector (F.dynamic k).model] :
    LayoutRep.Selector (HasDynamicLayoutRep.model (T := F.Value)) :=
  F.liftSelector F.dynamic s

end Value

/-- Flatten only after choosing an executable selector. The abstract blob
denotes this one image without asserting uniqueness among valid images. -/
def flatten {g : T → Layout} {M : LayoutRep.Model T g} (s : LayoutRep.Selector M) (x : T) :
    Blob := Blob.ofBytes (s.encode x)

abbrev flattenOf [HasLayout T] [HasLayoutRep T] [s : LayoutRep.Selector (layoutRep T)]
    (x : T) : Blob := flatten s x

abbrev flattenIn (abi : A) [HasLayoutIn abi T] [HasLayoutRepIn abi T]
    [s : LayoutRep.Selector (layoutRepIn abi T)] (x : T) : Blob := flatten s x

abbrev flattenDynamic [LayoutLike T] [HasDynamicLayoutRep T]
    [s : LayoutRep.Selector (HasDynamicLayoutRep.model (T := T))] (x : T) : Blob := flatten s x

variable {g : T → Layout} {M : LayoutRep.Model T g} (s : LayoutRep.Selector M) (x : T)

theorem flatten_valid : M.valid x (flatten s x).out := by
  rw [flatten, Blob.out_ofBytes]
  exact s.mem x

theorem flatten_size : (flatten s x).out.size = (g x).size :=
  M.size_eq (flatten_valid s x)

theorem flatten_lift (selectors : ∀ k, LayoutRep.Selector (m k).model) (k : ι) (v : F.El k) :
    flatten (F.liftSelector m selectors) ⟨k, v⟩ = flatten (selectors k) v := rfl

end Silmaril.TypeFamily
