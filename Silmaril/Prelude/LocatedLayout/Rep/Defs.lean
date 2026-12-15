module

public import Silmaril.Prelude.LocatedLayout.Iso.Defs
public import Silmaril.Prelude.LayoutRep.Defs

/-! # Optional transport of byte models under alignment changes -/

@[expose] public section
namespace Silmaril.LocatedLayout

universe u v w
variable {T : Type u} {U : Type v} {A : Type w}

namespace LayoutOnlyIso
variable {g : T → Layout} {h : U → Layout} (i : LayoutOnlyIso g h)

@[instance_reducible] def toLayoutIso : LayoutIso T U :=
  ⟨i.equiv, i.equiv.symm, i.equiv.left_inv, i.equiv.right_inv⟩

def ofLayoutIso (e : LayoutIso T U) (width : ∀ x, (g x).size = (h (e.toFun x)).size) :
    LayoutOnlyIso g h :=
  ⟨⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩, width⟩

/-- Construct a model with exactly the source images, including all choices of padding. -/
def pull (M : LayoutRep.Model U h) : LayoutRep.Model T g where
  valid x := M.valid (i.equiv x)
  mask x := M.mask (i.equiv x)
  nonempty x := M.nonempty (i.equiv x)
  size_eq hx := (M.size_eq hx).trans (i.size_eq _).symm
  padding_irrel := M.padding_irrel

@[instance_reducible] def selector {M : LayoutRep.Model U h} (s : LayoutRep.Selector M) :
    LayoutRep.Selector (i.pull M) :=
  ⟨fun x => s.encode (i.equiv x), fun x => s.mem (i.equiv x)⟩

end LayoutOnlyIso

namespace Realigned
variable {m : Mode} {r : Request}

instance : LayoutIso (Realigned m r T) T :=
  ⟨value, mk, (equiv m r T).left_inv, (equiv m r T).right_inv⟩

section Default
variable [Resolve ScalarABI.Target.x86_64SysV r]

instance [HasLayout T] [HasLayoutRep T] : HasLayoutRep (Realigned m r T) :=
  ⟨(iso m r T).pull (layoutRep T)⟩

instance [HasLayout T] [HasLayoutRep T] [s : LayoutRep.Selector (layoutRep T)] :
    LayoutRep.Selector (layoutRep (Realigned m r T)) := (iso m r T).selector s

instance [LayoutLike T] [HasDynamicLayoutRep T] : HasDynamicLayoutRep (Realigned m r T) :=
  ⟨(dynamicIso m r T).pull HasDynamicLayoutRep.model⟩

instance [LayoutLike T] [HasDynamicLayoutRep T]
    [s : LayoutRep.Selector (HasDynamicLayoutRep.model (T := T))] :
    LayoutRep.Selector (HasDynamicLayoutRep.model (T := Realigned m r T)) :=
  (dynamicIso m r T).selector s

end Default

variable (abi : A) [Resolve abi r] [HasLayoutIn abi T] [HasLayoutRepIn abi T]

instance : HasLayoutRepIn abi (Realigned m r T) :=
  ⟨(isoIn m r abi T).pull (layoutRepIn abi T)⟩

instance [s : LayoutRep.Selector (layoutRepIn abi T)] :
    LayoutRep.Selector (layoutRepIn abi (Realigned m r T)) := (isoIn m r abi T).selector s

end Realigned
end Silmaril.LocatedLayout
