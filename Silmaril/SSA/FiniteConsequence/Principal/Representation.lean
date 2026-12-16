module

public import Silmaril.SSA.FiniteConsequence.Principal.Model
public import Silmaril.SSA.CalculusInstitution.KleisliImageSatisfaction

/-! # The representing object is the powerset paired with a proposition -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence.Principal

open CategoryTheory Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u
variable {D A : Type u}

def decode (v : D ⟶ Set A × Prop) : Hom D A := guard (fun d => (v d).1) {d | (v d).2}

def encode (f : Hom D A) : D ⟶ Set A × Prop := ↾fun d => (f.val.ret d, f.val.small {d})

theorem encode_decode (v : D ⟶ Set A × Prop) : encode (decode v) = v := by
  apply ConcreteCategory.hom_ext
  intro d
  exact Prod.ext rfl (propext Set.singleton_subset_iff)

theorem decode_encode (f : Hom D A) : decode (encode f) = f :=
  Subtype.ext (Arrow.ext rfl (fun X => (small_iff f X).symm))

/-- The existing Kleisli image construction supplies strength and
Elgot iteration on this representing object. -/
def representation : Representation model.{u}.toIndexedFreyd where
  obj A := Set A × Prop
  repr _ := {
    homEquiv := ⟨decode, encode, encode_decode, decode_encode⟩
    homEquiv_comp v w := Subtype.ext (Arrow.ext rfl (fun X =>
      (Set.image_subset_iff (f := v) (s := X) (t := {d | (w d).2})).symm)) }

end Silmaril.SSA.FiniteConsequence.Principal
