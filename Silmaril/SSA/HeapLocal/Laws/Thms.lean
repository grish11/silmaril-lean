module

public import Silmaril.SSA.HeapLocal.Strength.Thms

import Silmaril.Proofs.SSA.HeapLocal.Laws

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {X X' Y Y' Z : Family A H} (b : Bool)

theorem strength_natural (f : Hom X X') (g : Hom Y Y') :
    (strength b X Y).comp (map b (tensorMap f g)) =
      (tensorMap f (map b g)).comp (strength b X' Y') :=
  Proofs.strength_natural b f g

/-- (S1) Compatibility with the left unitor. -/
theorem strength_unitor (Y : Family A H) :
    (strength b (HeapSlice.unit A H) Y).comp (map b ((laws A H).leftUnitor Y).hom) =
      ((laws A H).leftUnitor (T b Y)).hom :=
  Proofs.strength_unitor b Y

/-- (S2) Compatibility with reassociation. -/
theorem strength_assoc (X Y Z : Family A H) :
    (strength b (tensor X Y) Z).comp (map b (reassoc X Y Z)) =
      ((reassoc X Y (T b Z)).comp (tensorMap (Hom.id X) (strength b Y Z))).comp
        (strength b X (tensor Y Z)) :=
  Proofs.strength_assoc b X Y Z

/-- (S3) Compatibility with the monad unit. -/
theorem strength_unit (X Y : Family A H) :
    (tensorMap (Hom.id X) (HeapLocal.unit b Y)).comp (strength b X Y) = HeapLocal.unit b (tensor X Y) :=
  Proofs.strength_unit b X Y

/-- (S4) Compatibility with Kleisli extension, including partial computations. -/
theorem strength_extend (X : Family A H) (f : Hom Y (T b Z)) :
    (tensorMap (Hom.id X) (extend f)).comp (strength b X Z) =
      (strength b X Y).comp (extend ((tensorMap (Hom.id X) f).comp (strength b X Z))) :=
  Proofs.strength_extend b X f

end Silmaril.SSA.HeapLocal
