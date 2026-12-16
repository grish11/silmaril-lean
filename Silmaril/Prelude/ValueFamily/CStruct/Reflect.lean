module

public import Silmaril.Prelude.ValueFamily.CStruct.Layout
public import Silmaril.Prelude.ValueFamily.Slots
public import Silmaril.Prelude.CReflect.Typed

/-! # Typed C reflection for the selected family and ABI -/

@[expose] public section
namespace Silmaril.ValueFamily.CStruct

variable {A ι : Type} (abi : A) (F : Type) [Family.{0,0,0} F] [Ordered F] [Labels F]
variable {packed : Bool}

/-- The slot index is the original tag. Missing labels display as empty strings. -/
abbrev slots : CReflect.Slots where
  count := Ordered.count F
  Index := Tag F
  toFin := toFin F
  fromFin := fromFin F
  from_to := Ordered.from_to
  to_from := Ordered.to_from
  name t := (label? F t).getD ""
  type := El F

instance : CReflect.StructLike (CStruct abi F packed) := ⟨slots F⟩

instance : SlotMap F (slots F) where
  count_eq := rfl
  type_eq t := by simp [slots, fromFin, toFin, Ordered.from_to]
  label_eq t n h := by simp [slots, fromFin, toFin, Ordered.from_to, h]

variable [l : FieldLayouts abi F] [r : FieldTrees abi F ι]

def provider (t : Tag F) : CReflect.Provider (El F t) ι (.explicit abi) :=
  @CReflect.Provider.explicit _ _ _ abi (l.atTag t) (r.atTag t)

def members (j : Fin (Ordered.count F)) : LayoutTree.Tree ι :=
  let t := fromFin F j
  .named ((slots F).name t) (provider abi F t).tree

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

def group (packed : Bool := false) : CReflect.Group .struct (slots F) (tree abi F packed) :=
  ⟨packed, members abi F, rfl, fun _ => rfl⟩

theorem group_member (t : Tag F) (packed : Bool) :
    (group abi F packed).member t = (provider abi F t).tree := by
  change (provider abi F (fromFin F (toFin F t))).tree = _
  rw [show fromFin F (toFin F t) = t from Ordered.from_to t]

instance : CReflect.HasBindingIn abi (CStruct abi F packed) ι := ⟨.record (group abi F packed)⟩

instance : CReflect.CTypeLikeIn abi (CStruct abi F packed) ι where
  providers := provider abi F
  agrees := ⟨rfl, fun t => congrArg CReflect.unlabel (group_member abi F t packed)⟩

instance : CReflect.HasBinding (CStruct abi F packed) ι :=
  CReflect.HasBindingIn.select abi _ rfl

instance : CReflect.CTypeLike (CStruct abi F packed) ι :=
  CReflect.CTypeLikeIn.select abi _ rfl

end Silmaril.ValueFamily.CStruct
