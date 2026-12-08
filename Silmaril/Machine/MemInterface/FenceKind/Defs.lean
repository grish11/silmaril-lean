module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Limits.IsInitial

/-!
# Category of fence-kind types

**`FenceKindCat`** is the category whose
- **objects** are `Type` (types of fence kinds), and
- **morphisms** `K ⟶ K'` are **injective functions** (renamings).

Injective functions are the right morphisms because a renaming should not
collapse distinct fence kinds: an `sfence` is not an `mfence`.  Composition of
injective functions is injective, and the identity is injective, so this is a
well-formed category.

The **initial object** is `PEmpty`: there is a unique injection `PEmpty → K`
for every type `K`, given by `PEmpty.elim`.

This file defines:
- `FenceKindCat`: the category of fence-kind types
- `FenceKindCat.instCategory`: the Category instance
- `FenceKindCat.Hom`: the subtype of injective functions
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.FenceKind

open CategoryTheory

/-- The category of fence-kind types with injective maps (renamings) as
morphisms. We work in `Type` to match the barrier type parameter of the V2
interface. -/
def FenceKindCat : Type 1 := Type

namespace FenceKindCat

/-- A morphism `K ⟶ K'` is an injective function (renaming of fence kinds). -/
def Hom (K K' : FenceKindCat) : Type :=
  { f : K → K' // Function.Injective f }

/-- Category instance: identity and composition of injective functions. -/
instance instCategory : CategoryTheory.Category.{0, 1} FenceKindCat where
  Hom    := Hom
  id   _ := ⟨id, Function.injective_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The underlying function of a fence morphism. -/
abbrev Hom.fn {K K' : FenceKindCat} (f : K ⟶ K') : K → K' := f.1

/-- A fence morphism is injective. -/
theorem Hom.injective {K K' : FenceKindCat} (f : K ⟶ K') : Function.Injective f.fn :=
  f.2

/-- Two morphisms are equal iff their underlying functions are equal. -/
theorem Hom.ext {K K' : FenceKindCat} {f g : K ⟶ K'} (h : f.fn = g.fn) : f = g :=
  Subtype.ext h

/-- Two morphisms are equal iff they agree on every element. -/
theorem Hom.ext_iff {K K' : FenceKindCat} {f g : K ⟶ K'} :
    f = g ↔ ∀ k, f.fn k = g.fn k :=
  ⟨fun h k => congrFun (congrArg Subtype.val h) k,
   fun h => Subtype.ext (funext h)⟩

end FenceKindCat

end Silmaril.Machine.MemInterface.FenceKind
