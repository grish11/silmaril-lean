module

public import Silmaril.Logic.WhileInstitution.Signatures.Defs

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.Signatures

open CategoryTheory Silmaril.Semantics.While Silmaril.Logic.WhileInstitution.Signatures

universe u v i w x

variable {Sign : Type u} [Category.{v} Sign]
  (I : Sign ⥤ Type i) (V : Type w) (X : Sign ⥤ Type x)
  {S T : Sign} (σ : S ⟶ T)

/-- The self-assignment witnesses a name even when the value type is empty. -/
theorem atoms_map_injective_iff :
    Function.Injective ((atoms I V X).map σ) ↔
      Function.Injective (I.map σ) ∧ Function.Injective (X.map σ) := by
  constructor
  · intro h
    constructor
    · intro a b e
      have eq : (Atom.assign a (.var a) : Atom _ V (X.obj S)) = .assign b (.var b) :=
        h (congrArg (fun y => Atom.assign y (.var y)) e)
      exact (Atom.assign.inj eq).1
    · intro a b e
      have eq : (Atom.extra a : Atom (I.obj S) V _) = .extra b :=
        h (congrArg Atom.extra e)
      exact Atom.extra.inj eq
  · exact fun h => Atom.map_injective h.1 h.2

end Silmaril.Proofs.Logic.WhileInstitution.Signatures
