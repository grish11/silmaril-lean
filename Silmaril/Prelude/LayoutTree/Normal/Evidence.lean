module

public import Silmaril.Prelude.LayoutTree.Defs

/-! Shape certificates that a declaration generator can publish without traversal or codecs. -/

@[expose] public section
namespace Silmaril

universe u v
variable {ι : Type} {A : Type v}

/-- Check declarations, including the element declaration of a zero-length array. -/
def CLayout.Ty.structOnly : CLayout.Ty ι → Bool
  | .leaf _ => true
  | .array t _ => t.structOnly
  | .record .struct _ _ ms => decide (∀ i, (ms i).structOnly = true)
  | .record .union .. => false

class HasConjLayoutTree (T : Type u) (ι : outParam Type) [HasLayout T] [HasLayoutTree T ι] :
    Prop where
  structOnly : (treeOf T).ty.structOnly = true

class HasConjLayoutTreeIn (abi : A) (T : Type u) (ι : outParam Type)
    [HasLayoutIn abi T] [HasLayoutTreeIn abi T ι] : Prop where
  structOnly : (treeIn abi T).ty.structOnly = true

end Silmaril
