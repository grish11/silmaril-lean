module

import Silmaril.Formats.Sqlite.File.Header.Blob.Category.Thms

namespace Silmaril.Formats.Sqlite.File.Header

open CategoryTheory CategoryTheory.Limits

-- The unique validating map returns the original bytes and their interpretation.
example (X : ValidSpecificObj) (x : X.obj.carrier) :
    ((SpecificObj.validatedTerminal.from X).hom.fn x).raw = X.obj.value x :=
  (SpecificObj.validatedTerminal.from X).hom.respects x

example (X : ValidSpecificObj) (f g : X ⟶ SpecificObj.validated) : f = g :=
  SpecificObj.validatedTerminal.hom_ext f g

example : IsInitial (Opposite.op SpecificObj.validated) := SpecificObj.validatedTerminal.op

-- Reflection reverses membership implications, not the carrier function.
example {X Y : ValidImagesObj .reflect} (f : X ⟶ Y) (s : ByteArray) (x : X.obj.carrier)
    (seen : ImagesObj.Matches Y s (f.hom.fn x)) : ImagesObj.Matches X s x :=
  ImagesObj.map_prefix f s x seen

example (X : ValidImagesObj .preserve) : X ⟶ Silmaril.Header.ImagesObj.full Raw Raw.Valid :=
  (ImagesObj.fullTerminal Raw.Valid).from X

example (X : ValidImagesObj .reflect) : X ⟶ Silmaril.Header.ImagesObj.empty Raw Raw.Valid :=
  (ImagesObj.emptyTerminal Raw.Valid).from X

example (X : ValidImagesObj .exact) : X ⟶ Silmaril.Header.ImagesObj.subsets Raw Raw.Valid :=
  (ImagesObj.subsetsTerminal Raw.Valid).from X

example (h : Raw.Validated) :
    ¬ Nonempty (IsInitial ((SpecificObj.toImages .reflect).obj SpecificObj.validated)) :=
  Silmaril.Header.ImagesObj.not_initial_of_point Raw Raw.Valid _ h

example (m : Silmaril.Header.Mode) :
    SpecificObj.toImages (P := Raw.Valid) .exact ⋙ Silmaril.Header.ImagesObj.weaken m =
      SpecificObj.toImages m :=
  Silmaril.Header.SpecificObj.toImages_weaken m

end Silmaril.Formats.Sqlite.File.Header
