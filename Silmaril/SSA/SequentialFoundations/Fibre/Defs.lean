module

public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms

/-!
# The category at a fixed parameter

New Silmaril construction for Neel Krishnaswami, *ssa-v2*,
notes/proofs.md §§1.1–1.2. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- Objects of the category with arrows from A to B in context Γ.
A wrapper keeps the computation category distinct from the value category. -/
structure Fibre (K : IndexedFreyd.{w} V) (Γ : V) where
  val : V

/-- Keep the parameter and discard the previous input when sequencing. -/
def sequence (K : IndexedFreyd.{w} V) {Γ A B C : V}
    (f : K.Hom (Γ ⊗ A) B) (g : K.Hom (Γ ⊗ B) C) : K.Hom (Γ ⊗ A) C :=
  K.bind f (K.reidx (fst Γ A ▷ B) g)

end SSA.SequentialFoundations
