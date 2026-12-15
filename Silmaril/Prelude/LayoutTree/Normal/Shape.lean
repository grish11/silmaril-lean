module

public import Silmaril.Prelude.LayoutTree.Thms
public import Silmaril.Prelude.LayoutTree.Normal.Evidence

/-! Declaration-level evidence for projecting a tree to a conjunction. -/

@[expose] public section
namespace Silmaril

variable {α : Type}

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
