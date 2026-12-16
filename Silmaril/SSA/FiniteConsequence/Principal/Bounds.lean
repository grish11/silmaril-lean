module

public import Silmaril.SSA.FiniteConsequence.Principal.Representation
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Directed choices of small sets for the effectful instructions -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence.Principal

open _root_.SSA Filter Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u
variable {S : Sig} (I : Interp S ideals.{u})

abbrev op (e : S.EOp) : Arrow (I.ty (S.esrc e)) (I.ty (S.etrg e)) := I.eop e

/-- No finiteness condition on S. Each coordinate chooses one
member of the given instruction's ideal. -/
def Bounds := (e : S.EOp) → {X : Set (I.ty (S.esrc e)) // (op I e).small X}

instance : PartialOrder (Bounds I) := inferInstanceAs (PartialOrder
  ((e : S.EOp) → {X : Set (I.ty (S.esrc e)) // (op I e).small X}))

def empty : Bounds I := fun e => ⟨∅, (op I e).empty⟩

instance : Nonempty (Bounds I) := ⟨empty I⟩

def join (s t : Bounds I) : Bounds I :=
  fun e => ⟨(s e).val ∪ (t e).val, ((op I e).union _ _).mpr ⟨(s e).property, (t e).property⟩⟩

instance : IsDirectedOrder (Bounds I) :=
  ⟨fun s t => ⟨join I s t, fun _ => Set.subset_union_left, fun _ => Set.subset_union_right⟩⟩

/-- Keep all sorts, pure maps and returning relations literally
unchanged and restrict the ideal of each primitive to subsets of its bound. -/
def approx (s : Bounds I) : Interp S model.{u} where
  base := I.base
  pop := I.pop
  eop e := guard (op I e).ret (s e).val

/-- An actual strong Elgot monad and interpretation on the original
base and signature. -/
def realizeAt (s : Bounds I) : Monadic (Type u) S :=
  realize ⟨model, approx I s⟩ representation

theorem sorts (s : Bounds I) : (realizeAt I s).interp.base = I.base := rfl

theorem operations (s : Bounds I) (p : S.POp) : (realizeAt I s).interp.pop p = I.pop p := rfl

end Silmaril.SSA.FiniteConsequence.Principal
