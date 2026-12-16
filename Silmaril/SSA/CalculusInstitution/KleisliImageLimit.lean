module

public import Silmaril.SSA.CalculusInstitution.KleisliImageSequences
import Silmaril.Proofs.SSA.CalculusInstitution.KleisliImageSequences

/-! # Essential surjectivity already fails over Set -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory
open _root_.SSA (Sig IndexedElgotFreyd Distributive Interp)
open _root_.SSA.TypeModel (rel)

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (E : IndexedElgotFreyd.{w} V) {Δ A : V} {S : Sig}

/-- A generic computation would impose its own finite bound on all
substitutions. A sequence that changes at that bound refutes this. -/
theorem unrepresented (x y : E.Hom Δ A) (h : x ≠ y) :
    ¬ (computations (sequences E).toIndexedFreyd A).IsRepresentable :=
  Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.unrepresented E x y h

/-- Failure for a singleton result, using the empty and total relations. -/
theorem rel_unrepresented :
    ¬ (computations (sequences rel.{u}).toIndexedFreyd PUnit).IsRepresentable :=
  unrepresented rel (Δ := PUnit) (fun _ => Set.univ) (fun _ => ∅)
    (fun e => Set.univ_nonempty.ne_empty (congrFun e PUnit.unit))

/-- Any interpretation of the pure profiles suffices. All effectful primitives
can be interpreted by failure, even if their result types are empty. -/
def countermodel (I : Categorical (Type u) S) : Categorical (Type u) S :=
  ⟨sequences rel, constantInterp rel ⟨I.interp.base, I.interp.pop, fun _ _ => ∅⟩⟩

theorem countermodel_outside (I : Categorical (Type u) S) :
    ¬ (embed (Type u) S).essImage (countermodel I) :=
  fun h => rel_unrepresented ((essImage_iff _).mp h PUnit)

/-- Over Set the only essentially surjective components are empty.
A signature can have no interpretation, for example with a pure map 1 → 0. -/
theorem set_essSurj_iff (S : Sig) :
    (embed (Type u) S).EssSurj ↔ IsEmpty (Categorical (Type u) S) :=
  ⟨fun h => ⟨fun I => countermodel_outside I (h.mem_essImage _)⟩,
    fun h => ⟨fun I => (h.false I).elim⟩⟩

namespace Examples

/-- Nullary instructions with no possible return value. -/
abbrev noReturn (pure effect : Type) : Sig :=
  ⟨Empty, pure, effect, fun _ => .unit, fun _ => .zero, fun _ => .unit, fun _ => .zero⟩

def failureModel (EOp : Type) : Categorical Type (noReturn Empty EOp) :=
  ⟨rel, ⟨Empty.elim, fun p => p.elim, fun _ _ => ∅⟩⟩

/-- Includes the empty signature and one that can only perform effects. -/
theorem failure_not_surjective (EOp : Type) : ¬ (embed Type (noReturn Empty EOp)).EssSurj :=
  fun h => ((set_essSurj_iff _).mp h).false (failureModel EOp)

/-- The same profile for a pure instruction has no interpretation in Set. -/
theorem impossible_pure (EOp : Type) : IsEmpty (Categorical Type (noReturn Unit EOp)) :=
  ⟨fun I => PEmpty.elim (I.interp.pop () PUnit.unit)⟩

end Examples
end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
