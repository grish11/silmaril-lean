module

public import Silmaril.Prelude.LayoutTree.Normal.Shape
import Silmaril.Proofs.Prelude.LayoutTree.Normal.Shape

/-! # Default and profile-specific projections of the selected layout tree -/

@[expose] public section
namespace Silmaril

open LayoutTree
universe u v
variable {ι : Type} {A : Type v}

/-- Every total tree already determines its DNF. Share the original provider. -/
abbrev HasDNFLayoutTree := HasLayoutTree
abbrev HasDNFLayoutTreeIn := @HasLayoutTreeIn

def dnfOf (T : Type u) [HasLayout T] [HasDNFLayoutTree T ι] : TopUnion ι :=
  (treeOf T).flatten

def dnfIn (abi : A) (T : Type u) [HasLayoutIn abi T] [HasDNFLayoutTreeIn abi T ι] : TopUnion ι :=
  (treeIn abi T).flatten

@[simp] theorem dnfOf_layout (T : Type u) [HasLayout T] [HasDNFLayoutTree T ι] :
    (dnfOf T).layout = layoutOf T := treeOf_layout T

@[simp] theorem dnfIn_layout (abi : A) (T : Type u) [HasLayoutIn abi T]
    [HasDNFLayoutTreeIn abi T ι] : (dnfIn abi T).layout = layoutIn abi T :=
  treeIn_layout abi T

class HasConjLayoutTree (T : Type u) (ι : outParam Type) [HasLayout T] [HasLayoutTree T ι] :
    Prop where
  structOnly : (treeOf T).ty.structOnly = true

class HasConjLayoutTreeIn (abi : A) (T : Type u) (ι : outParam Type)
    [HasLayoutIn abi T] [HasLayoutTreeIn abi T ι] : Prop where
  structOnly : (treeIn abi T).ty.structOnly = true

/-- Only applies to the inherited default tree. A selected override requires its own proof. -/
instance (priority := low) (T : Type u) [HasLayoutIn ScalarABI.Target.x86_64SysV T]
    [HasLayoutTreeIn ScalarABI.Target.x86_64SysV T ι]
    [h : HasConjLayoutTreeIn ScalarABI.Target.x86_64SysV T ι] : HasConjLayoutTree T ι :=
  ⟨h.structOnly⟩

theorem LayoutTree.Tree.isConj (t : Tree ι) (h : t.ty.structOnly = true) :
    t.general.IsConj := Proofs.Prelude.LayoutTree.walk_isConj t h {}

def conjOf (T : Type u) [HasLayout T] [HasLayoutTree T ι] [h : HasConjLayoutTree T ι] :
    Conj (Placed ι) :=
  (treeOf T).general.toConj ((treeOf T).isConj h.structOnly)

def conjIn (abi : A) (T : Type u) [HasLayoutIn abi T] [HasLayoutTreeIn abi T ι]
    [h : HasConjLayoutTreeIn abi T ι] : Conj (Placed ι) :=
  (treeIn abi T).general.toConj ((treeIn abi T).isConj h.structOnly)

@[simp] theorem conjOf_general (T : Type u) [HasLayout T] [HasLayoutTree T ι]
    [HasConjLayoutTree T ι] : (conjOf T).general = (treeOf T).general :=
  General.toConj_general _ _

@[simp] theorem conjIn_general (abi : A) (T : Type u) [HasLayoutIn abi T]
    [HasLayoutTreeIn abi T ι] [HasConjLayoutTreeIn abi T ι] :
    (conjIn abi T).general = (treeIn abi T).general := General.toConj_general _ _

end Silmaril
