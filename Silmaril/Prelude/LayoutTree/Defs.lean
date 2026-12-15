module

public import Silmaril.Prelude.Layout.Defs
public import Silmaril.Prelude.CLayout.Defs

/-! # Resolved C object trees

Leaves retain their ID alongside the selected geometry. Member indices and
array indices are local to their parent. Names are transparent to placement.
-/

@[expose] public section
namespace Silmaril
namespace LayoutTree

/-- Packing changes only direct member alignment. An array stores one element tree. -/
inductive Tree (ι : Type) where
  | leaf (id : ι) (storage : Layout)
  | named (name : String) (inner : Tree ι)
  | array (elem : Tree ι) (count : Nat)
  | record (kind : CLayout.Kind) (packed : Bool) (n : Nat) (members : Fin n → Tree ι)

variable {ι A : Type}

def Tree.layout : Tree ι → Layout
  | .leaf _ f => f
  | .named _ t => t.layout
  | .array t n => let f := t.layout; { f with size := f.size * n }
  | .record k p _ ms => (CLayout.aggregate k p fun i => (ms i).layout).field

instance : LayoutLike (Tree ι) := ⟨Tree.layout⟩

/-- Forget resolved storage and labels. Member order, packing and leaf IDs remain. -/
def Tree.ty : Tree ι → CLayout.Ty ι
  | .leaf id _ => .leaf id
  | .named _ t => t.ty
  | .array t n => .array t.ty n
  | .record k p n cs => .record k p n fun i => (cs i).ty

/-- Resolve every leaf using the same profile, including inside nested records. -/
def resolve (abi : A) [ABI.Aligned abi ι] : CLayout.Ty ι → Tree ι
  | .leaf id => .leaf id (ABI.field abi id)
  | .array t n => .array (resolve abi t) n
  | .record k p n ms => .record k p n fun i => resolve abi (ms i)

@[simp] theorem resolve_layout (abi : A) [ABI.Aligned abi ι] (t : CLayout.Ty ι) :
    (resolve abi t).layout = t.field abi := by
  induction t <;> simp [resolve, Tree.layout, CLayout.Ty.field, *]

end LayoutTree

universe u v
variable {A : Type v}

/-- The tree describes exactly the geometry selected for this type. -/
class HasLayoutTree (T : Type u) (ι : outParam Type) [HasLayout T] where
  tree : LayoutTree.Tree ι
  layout_eq : tree.layout = layoutOf T

class HasLayoutTreeIn (abi : A) (T : Type u) (ι : outParam Type) [HasLayoutIn abi T] where
  tree : LayoutTree.Tree ι
  layout_eq : tree.layout = layoutIn abi T

abbrev treeOf (T : Type u) {ι : Type} [HasLayout T] [HasLayoutTree T ι] : LayoutTree.Tree ι :=
  HasLayoutTree.tree T

abbrev treeIn (abi : A) (T : Type u) {ι : Type} [HasLayoutIn abi T]
    [HasLayoutTreeIn abi T ι] : LayoutTree.Tree ι := HasLayoutTreeIn.tree abi T

/-- A partial provider can describe an incomplete declaration without inventing storage. -/
class LookupLayoutTree (T : Type u) (ι : outParam Type) where
  tree? : Option (LayoutTree.Tree ι)

class LookupLayoutTreeIn (abi : A) (T : Type u) (ι : outParam Type) where
  tree? : Option (LayoutTree.Tree ι)

instance (priority := low) (T : Type u) {ι : Type} [HasLayout T] [HasLayoutTree T ι] :
    LookupLayoutTree T ι := ⟨some (treeOf T)⟩

instance (priority := low) (abi : A) (T : Type u) {ι : Type} [HasLayoutIn abi T]
    [HasLayoutTreeIn abi T ι] : LookupLayoutTreeIn abi T ι := ⟨some (treeIn abi T)⟩

instance (priority := low) {B : Type} (abi : B) (T : Type)
    [ABI.Aligned abi ScalarABI.CScalar] [CLayout.HasType T] :
    HasLayoutTreeIn abi T ScalarABI.CScalar :=
  ⟨LayoutTree.resolve abi (CLayout.HasType.ty T), LayoutTree.resolve_layout abi _⟩

instance (priority := low) (T : Type u) {ι : Type}
    [HasLayoutIn ScalarABI.Target.x86_64SysV T] [HasLayoutTreeIn ScalarABI.Target.x86_64SysV T ι] :
    HasLayoutTree T ι :=
  ⟨treeIn ScalarABI.Target.x86_64SysV T, HasLayoutTreeIn.layout_eq⟩

end Silmaril
