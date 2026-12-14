module

public import Silmaril.Prelude.Header.Category.Defs
public import Silmaril.Prelude.Image.Category.Thms

/-! # Specializing image morphisms to whole-header bytes -/

public section

namespace Silmaril.Header

universe u
variable {R : Type u} [Blob.Image R] [Blob.Canon R] [Faithful R]

/-- Injective singleton encodings also reflect each of the three comparisons. -/
theorem Mode.blob_iff (m : Mode) {X Y : Type u} [Image R X] [Blob.Image X] [Images R X]
    [Image R Y] [Blob.Image Y] [Images R Y] (x : X) (y : Y) :
    (∀ r : R, m.rel (IsImage x r) (IsImage y r)) ↔
      (∀ b, m.rel (Blob.IsImage x b) (Blob.IsImage y b)) := by
  cases m <;> first
    | exact Images.inclusion_iff x y | exact Images.inclusion_iff y x | exact Images.imageEq_iff x y

namespace SpecificObj
export Image.SpecificObj
  (asImages toImages toImages_forget toImages_inclusion toImages_weaken fullyFaithfulToImages
   satisfies restrictionIso intersectionIso intersectionEquivalence restrictionIso_inclusion
   inclusion_id inclusion_comp inclusion_forget toRaw rawTerminal rawOpInitial toRestricted
   restrictedTerminal restrictedOpInitial isoRestricted terminalOfEquiv restrictedMap
   toRestricted_inclusion restrictedMap_comp)
end SpecificObj

namespace ImagesObj
export Image.ImagesObj
  (weaken weaken_exact weaken_forget weaken_inclusion satisfies restrictionIso intersectionIso
   intersectionEquivalence restrictionIso_inclusion inclusion_id inclusion_comp inclusion_forget
   full fullTerminal empty emptyTerminal subsets toSubsets subsetsTerminal
   not_initial_of_point raw_not_preserving_terminal raw_not_reflecting_terminal)
end ImagesObj

end Silmaril.Header
