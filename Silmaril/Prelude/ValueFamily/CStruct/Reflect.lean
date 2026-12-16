module

public import Silmaril.Prelude.ValueFamily.CStruct.Layout
public import Silmaril.Prelude.ValueFamily.FieldProviders

/-! # Typed C reflection for the selected family and ABI -/

@[expose] public section
namespace Silmaril.ValueFamily.CStruct

variable {Fam : Type _} {A ι : Type} (abi : A) (F : Fam) [Family.{_,0,0} F] [Ordered F] [Labels F]
variable {packed : Bool}

instance : CReflect.StructLike (CStruct abi F packed) := ⟨orderedSlots F⟩

variable [l : FieldLayouts abi F] [r : FieldTrees abi F ι]

def members (j : Fin (Ordered.count F)) : LayoutTree.Tree ι :=
  let t := fromFin F j
  .named ((orderedSlots F).name t) (fieldProvider abi F t).tree

def tree (packed : Bool := false) : LayoutTree.Tree ι :=
  .record .struct packed (Ordered.count F) (members abi F)

theorem members_layout (j : Fin (Ordered.count F)) :
    (members abi F j).layout = (l.atTag (fromFin F j)).layout :=
  (r.atTag (fromFin F j)).layout_eq

theorem tree_layout (packed : Bool) :
    (tree abi F packed).layout = (placement abi F packed).field :=
  congrArg (fun fs => (CLayout.aggregate .struct packed fs).field) (funext (members_layout abi F))

instance : HasLayoutTreeIn abi (CStruct abi F packed) ι :=
  ⟨tree abi F packed, tree_layout abi F packed⟩

instance : HasLayoutTree (CStruct abi F packed) ι :=
  ⟨tree abi F packed, tree_layout abi F packed⟩

def group (packed : Bool := false) : CReflect.Group .struct (orderedSlots F) (tree abi F packed) :=
  ⟨packed, members abi F, rfl, fun _ => rfl⟩

theorem group_member (t : Tag F) (packed : Bool) :
    (group abi F packed).member t = (fieldProvider abi F t).tree := by
  change (fieldProvider abi F (fromFin F (toFin F t))).tree = _
  rw [show fromFin F (toFin F t) = t from Ordered.from_to t]

instance : CReflect.HasBindingIn abi (CStruct abi F packed) ι := ⟨.record (group abi F packed)⟩

instance : CReflect.CTypeLikeIn abi (CStruct abi F packed) ι where
  providers := fieldProvider abi F
  agrees := ⟨rfl, fun t => congrArg CReflect.unlabel (group_member abi F t packed)⟩

instance : CReflect.HasBinding (CStruct abi F packed) ι :=
  CReflect.HasBindingIn.select abi _ rfl

instance : CReflect.CTypeLike (CStruct abi F packed) ι :=
  CReflect.CTypeLikeIn.select abi _ rfl

end Silmaril.ValueFamily.CStruct
