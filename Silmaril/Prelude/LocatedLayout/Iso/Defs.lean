module

public import Silmaril.Prelude.LocatedLayout.Alignment.Defs
public import Mathlib.Logic.Equiv.Defs

/-! # Value isomorphisms that can change alignment at fixed byte width -/

@[expose] public section
namespace Silmaril.LocatedLayout

universe u v w
variable {T : Type u} {U : Type v} {A : Type w}

/-- A geometry-only contract. It supplies no representation for either type. -/
structure LayoutOnlyIso (g : T → Layout) (h : U → Layout) where
  equiv : T ≃ U
  size_eq : ∀ x, (g x).size = (h (equiv x)).size

namespace LayoutOnlyIso
variable {g : T → Layout} {h : U → Layout} (i : LayoutOnlyIso g h)

def stronger : Prop := ∀ x, Stronger (g x) (h (i.equiv x))
def weaker : Prop := ∀ x, Weaker (g x) (h (i.equiv x))

def symm : LayoutOnlyIso h g :=
  ⟨i.equiv.symm, fun y => by simpa using (i.size_eq (i.equiv.symm y)).symm⟩

end LayoutOnlyIso

namespace Realigned
variable (m : Mode) (r : Request)

def equiv (T : Type u) : Realigned m r T ≃ T :=
  ⟨value, mk, fun _ => rfl, fun _ => rfl⟩

def iso (T : Type u) [HasLayout T] [Resolve ScalarABI.Target.x86_64SysV r] :
    LayoutOnlyIso (fun _ : Realigned m r T => layoutOf (Realigned m r T)) (fun _ : T => layoutOf T) :=
  ⟨equiv m r T, fun _ => rfl⟩

def isoIn (abi : A) (T : Type u) [HasLayoutIn abi T] [Resolve abi r] :
    LayoutOnlyIso (fun _ : Realigned m r T => layoutIn abi (Realigned m r T))
      (fun _ : T => layoutIn abi T) :=
  ⟨equiv m r T, fun _ => rfl⟩

def dynamicIso (T : Type u) [LayoutLike T] [Resolve ScalarABI.Target.x86_64SysV r] :
    LayoutOnlyIso (LayoutLike.layout (α := Realigned m r T)) (LayoutLike.layout (α := T)) :=
  ⟨equiv m r T, fun _ => rfl⟩

end Realigned
end Silmaril.LocatedLayout
