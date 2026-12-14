module

public import Silmaril.Prelude.OffsetSet.Category.Thms
public import Silmaril.Prelude.OffsetSet.Map.Thms

/-! # Map presentations in the finite offset category

A map has a canonical inverse conversion on its graph subfamily. Right
uniqueness alone suffices for partial maps. Finsupp also requires positivity.
-/

@[expose] public section

namespace Silmaril.OffsetSet.FiniteObj

open CategoryTheory
open Image (SpecificObj)

abbrev partialMaps : FiniteObj := of PartialMap
abbrev finsupps : FiniteObj := of (Nat →₀ Nat)

/-- Transport a projection-preserving equivalence with a family of sorted
layouts to an isomorphism in the ambient finite category. -/
def subtypeIso (X : FiniteObj) (P : Sorted → Prop)
    (e : X.obj.carrier ≃ {r // P r}) (ok : ∀ x, (e x).val = X.obj.value x) :
    X ≅ SpecificObj.ofFn Sorted {r // P r} Subtype.val _ (fun _ => trivial) :=
  let Y : SpecificObj Sorted P := ⟨X.obj, fun x => ok x ▸ (e x).property⟩
  (SpecificObj.inclusion (Q := fun _ => True) (fun _ _ => trivial)).mapIso
    (SpecificObj.isoRestricted Sorted P Y e ok)

def partialMapIso : partialMaps ≅ of Functional :=
  subtypeIso partialMaps _ partialMapEquiv fun _ => rfl

def finsuppIso : finsupps ≅ of PositiveFunctional :=
  subtypeIso finsupps _ finsuppEquiv fun _ => rfl

end Silmaril.OffsetSet.FiniteObj
