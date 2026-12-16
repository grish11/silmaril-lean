module

public import Silmaril.SSA.CalculusInstitution.KleisliImageElgot
public import Silmaril.SSA.CalculusInstitution.ModelReduct
public import Mathlib.CategoryTheory.EssentialImage

/-! # Essential image of the fully faithful model inclusion -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory
open _root_.SSA (Sig IndexedElgotFreyd Distributive StrongElgotMonad)

universe u v
variable (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

abbrev Categorical (S : Sig) := Model (id : IndexedElgotFreyd.{v} V → _) S
abbrev Monadic (S : Sig) := Model (monadBackground (V := V)) S

/-- The signature component of the existing Kleisli comorphism. -/
abbrev embed (S : Sig) : Monadic V S ⥤ Categorical V S :=
  modelInclusion id monadBackground S

def fullyFaithful (S : Sig) : (embed V S).FullyFaithful :=
  inclusionFullyFaithful id monadBackground S

variable {V} {S T : Sig} (I : Categorical V S) (r : Representation I.bg.toIndexedFreyd)

/-- Keep the base sorts and pure instructions. Encode every effectful instruction. -/
def realize : Monadic V S :=
  ⟨⟨r.elgot⟩, I.interp.map r.equiv⟩

/-- The representing maps give an actual isomorphism of interpretations. -/
def comparison : ModelIso I ((embed V S).obj (realize I r)) :=
  ⟨r.equiv, r.encode_iter, rfl⟩

theorem realize_restrict (f : SigMap T S) :
    realize (I.restrict f) r = (realize I r).restrict f :=
  congrArg (Model.mk (K := monadBackground (V := V)) (S := T) ⟨r.elgot⟩)
    (map_restrict (K := I.bg) (L := r.elgot.toIndexedElgotFreyd) r.equiv f I.interp)

/-- The background presheaves alone decide membership, independently of
the signature and its interpretation. -/
theorem essImage_iff : (embed V S).essImage I ↔ Representable I.bg.toIndexedFreyd :=
  ⟨fun ⟨J, ⟨e⟩⟩ => ((ofMonad J.bg.down.toStrongMonad).pull e.inv.equiv).representable,
    fun h => ⟨realize I h.choose, ⟨(asIso (show I ⟶ _ from comparison I h.choose)).symm⟩⟩⟩

/-- Reduct both preserves and reflects membership, even when the signature
map identifies operations or sends a sort to a compound type. -/
theorem essImage_restrict (f : SigMap T S) :
    (embed V T).essImage (I.restrict f) ↔ (embed V S).essImage I :=
  (essImage_iff (I.restrict f)).trans (essImage_iff I).symm

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
