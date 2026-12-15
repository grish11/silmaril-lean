module

public import Silmaril.Prelude.LayoutTree.Thms

/-! Declaration-level evidence for projecting a tree to a conjunction. -/

@[expose] public section
namespace Silmaril

variable {ι α : Type}

/-- Check declarations, including the element declaration of a zero-length array. -/
def CLayout.Ty.structOnly : CLayout.Ty ι → Bool
  | .leaf _ => true
  | .array t _ => t.structOnly
  | .record .struct _ _ ms => decide (∀ i, (ms i).structOnly = true)
  | .record .union .. => false

namespace LayoutTree

def General.IsConj : General α → Prop
  | .leaf _ => True
  | .all _ cs => ∀ i, (cs i).IsConj
  | .any .. => False

/-- Retain the exact product structure, positions and names from the original walk. -/
def General.toConj : (g : General α) → g.IsConj → Conj α
  | .leaf x, _ => .leaf x
  | .all n cs, h => .all n fun i => (cs i).toConj (h i)
  | .any .., h => False.elim h

@[simp] theorem General.toConj_general (g : General α) (h : g.IsConj) :
    (g.toConj h).general = g := by
  induction g <;> simp_all [toConj, Conj.general]
  exact False.elim h

end LayoutTree
end Silmaril
