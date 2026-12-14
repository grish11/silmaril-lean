module

public import Silmaril.Prelude.Header.Thms
public import Silmaril.Prelude.Image.Category.Defs

/-! # Header views of the ordinary image categories

The selected raw relation determines the byte relation by composition. The
checked constructors certify agreement with the carrier's own byte relation.
-/

@[expose] public section

namespace Silmaril.Header

export Image (Mode SpecificObj ImagesObj)

universe u
variable (R : Type u) [Blob.Image R]

namespace ImagesObj

export Image.ImagesObj (ofRel inclusion forget)

def of (m : Mode) (H : Type u) [Image R H] [Blob.Image H] [Images R H]
    (P : R → Prop) (ok : ∀ (h : H) (r : R), IsImage h r → P r) : ImagesObj R m P :=
  Image.ImagesObj.of R m H P ok

end ImagesObj

namespace SpecificObj

export Image.SpecificObj (ofFn raw restricted inclusion forget)

def of (H : Type u) [Image R H] [Blob.Image H] [Canon R H] [Specific R H]
    (P : R → Prop) (ok : ∀ h : H, P (project R h)) : SpecificObj R P :=
  Image.SpecificObj.of R H P ok

end SpecificObj
end Silmaril.Header
