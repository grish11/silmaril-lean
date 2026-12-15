module

import Silmaril.Prelude.Image.Partial.Thms

namespace Silmaril.ImageExamples

local instance : Image Nat Nat := Image.ofFn id
local instance : Canon Nat Nat := Canon.ofFn id

example : NoImage Nat (Image.Optional.mk (none : Option Nat)) := inferInstance
example : canon? Nat (Image.Optional.mk (some 5)) = some 5 := rfl
example : IsAtom Nat (Image.Optional.mk (none : Option Nat)) := PartialCanon.isAtom _
example : CanonImage (Image.Optional.mk (some 5)) 5 := (canon?_eq_some_iff _ _).1 rfl

-- Optional states need no evaluator. A present state can still be ambiguous.
local instance : Image Bool Unit := ⟨fun _ _ => True⟩

example : NoImage Bool (Image.Optional.mk (none : Option Unit)) := inferInstance
example : ¬ IsAtom Bool (Image.Optional.mk (some ())) := fun h =>
  Bool.noConfusion (h.unique (v := true) (w := false) trivial trivial)

end Silmaril.ImageExamples
