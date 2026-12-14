module

public import Silmaril.Prelude.Image.Category.Thms

/-! # Changing the projected value of specific objects -/

@[expose] public section

namespace Silmaril.Image.SpecificObj

open CategoryTheory CategoryTheory.Limits

universe u
variable {R S T : Type u} {P : R → Prop}

/-- Postcompose a projection, leaving carriers and functions unchanged.
Construct the bundle directly so instance search can reduce its carrier. -/
abbrev mapValue (g : R → S) : SpecificObj R P ⥤ SpecificObj S where
  obj X := ⟨@Image.SpecificBundle.mk _ X.obj.carrier
    (Image.ofFn (g ∘ X.obj.value)) (Canon.ofFn (g ∘ X.obj.value)), fun _ => trivial⟩
  map f := ObjectProperty.homMk ⟨f.hom.fn, fun x => congrArg g (f.hom.respects x)⟩

theorem mapValue_comp (g : R → S) (k : S → T) :
    mapValue (P := P) g ⋙ mapValue k = mapValue (k ∘ g) := rfl

theorem mapValue_forget (g : R → S) :
    mapValue (P := P) g ⋙ forget = forget := rfl

/-- An injective change of value reflects the arrow condition. -/
def fullyFaithfulMapValue (g : R → S) (inj : Function.Injective g) :
    (mapValue (P := P) g).FullyFaithful where
  preimage f := ObjectProperty.homMk ⟨f.hom.fn, fun x => inj (f.hom.respects x)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Normalize first and convert the result, or normalize the changed projection. -/
theorem toRaw_mapValue (g : R → S) (X : SpecificObj R) :
    (mapValue g).map (toRaw R X) ≫ toRaw S ((mapValue g).obj (raw R)) =
      toRaw S ((mapValue g).obj X) := rfl

/-- Any point rules out initiality because there is no map to the empty carrier. -/
theorem not_initial_of_point (X : SpecificObj R P) (x : X.obj.carrier) :
    ¬ Nonempty (IsInitial X) := fun ⟨t⟩ =>
  PEmpty.elim ((t.to (ofFn R PEmpty PEmpty.elim P fun a => a.elim)).hom.fn x)

end Silmaril.Image.SpecificObj
