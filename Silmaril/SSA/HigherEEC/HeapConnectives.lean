module

public import Silmaril.SSA.HigherEEC.HeapModel
public import Silmaril.SSA.HigherEEC.LinearConnectives
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Structural EEC† connectives in the separating heap algebra model

For a discrete external parameter B, the free algebra on B at the
empty footprint is a coproduct of B tensor units. The comparison works
for every stoup algebra, including algebras that are not free.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory Limits
open _root_.SSA (NomSepAlg)
open HeapSlice (Family Hom)
open HeapLocal (Store)
open HeapLocal.Algebra (Alg Free free adjunction one tensorAlg homAlg closedEquiv)

noncomputable section

variable {A H : Type} [DecidableEq A] [NomSepAlg A H] {B : Type}

/-- Select a discrete value at the empty footprint. -/
def pick (i : B) : Hom (HeapSlice.unit A H) (discrete B) :=
  ⟨fun _ => i, fun _ _ => rfl, fun _ => rfl⟩

def discreteMap {P : Family A H} (f : B → Hom (HeapSlice.unit A H) P) : Hom (discrete B) P :=
  ⟨fun i => f i (), fun π i => (f i).map_smul π (), fun i => (f i).map_fp ()⟩

def discreteColimit (B : Type) :
    IsColimit (Cofan.mk (discrete (A := A) (W := H) B) (fun i : B => pick i)) :=
  Cofan.IsColimit.mk _ (fun t => discreteMap t.inj) (fun _ _ => rfl)
    (fun _ _ e => Hom.ext fun i => congrArg (fun f : Hom (HeapSlice.unit A H) _ => f ()) (e i))

variable [Infinite A] [Store A H] {b : Bool}

theorem heapLimits (A H : Type) [DecidableEq A] [NomSepAlg A H] [Infinite A] [Store A H] (b : Bool) :
    HasLimitsOfSize.{0,0} (Alg A H b) :=
  has_limits_of_hasEqualizers_and_products

theorem heapColimits (A H : Type) [DecidableEq A] [NomSepAlg A H] [Infinite A] [Store A H] (b : Bool) :
    HasColimitsOfSize.{0,0} (Alg A H b) :=
  has_colimits_of_hasCoequalizers_and_coproducts

/-- The free separating algebra for an external value type. -/
abbrev dataAlg (b : Bool) (B : Type) : Alg A H b := Free b (discrete B)

def dataPoint (b : Bool) (i : B) : one A H b ⟶ dataAlg b B := (free A H b).map (pick i)

def dataColimit (b : Bool) (B : Type) :
    IsColimit (Cofan.mk (dataAlg (A := A) (H := H) b B) (fun i : B => dataPoint b i)) :=
  letI := (adjunction A H b).leftAdjoint_preservesColimits.{0,0}
  isColimitCofanMkObjOfIsColimit (free A H b) _ _ (discreteColimit B)

attribute [local instance] HeapLocal.Algebra.monoidal HeapLocal.Algebra.symmetric HeapLocal.Algebra.closed

variable (P Q : Alg A H b)

def injectData (i : B) : P ⟶ tensorAlg (dataAlg b B) P :=
  Linear.inject (C := Alg A H b) (dataPoint b) P i

def evalData (i : B) : homAlg (dataAlg b B) Q ⟶ Q :=
  Linear.evaluate (C := Alg A H b) (dataPoint b) Q i

def dataTensor (B : Type) : IsColimit (Cofan.mk (tensorAlg (dataAlg b B) P) (injectData P)) :=
  Linear.tensorColimit (C := Alg A H b) (dataPoint b) (dataColimit b B) P

def dataHom (B : Type) : IsLimit (Fan.mk (homAlg (dataAlg b B) Q) (evalData Q)) :=
  Linear.homLimit (C := Alg A H b) (dataPoint b) (dataColimit b B) Q

/-- EEC copower is separating tensor by the free discrete parameter. -/
def copowerTensor (B : Type) : (∐ fun _ : B => P) ≅ tensorAlg (dataAlg b B) P :=
  (colimit.isColimit _).coconePointUniqueUpToIso (dataTensor P B)

theorem copowerTensor_in (i : B) : Sigma.ι (fun _ : B => P) i ≫ (copowerTensor P B).hom = injectData P i :=
  colimit.comp_coconePointUniqueUpToIso_hom (dataTensor P B) ⟨i⟩

/-- The linear heap wand from the free parameter is the EEC power. -/
def homPowerIso (B : Type) : homAlg (dataAlg b B) Q ≅ ∏ᶜ fun _ : B => Q :=
  (dataHom Q B).conePointUniqueUpToIso (limit.isLimit _)

theorem homPowerIso_ev (i : B) : (homPowerIso Q B).hom ≫ Pi.π (fun _ : B => Q) i = evalData Q i :=
  limit.conePointUniqueUpToIso_hom_comp (dataHom Q B) ⟨i⟩

/-- Structural computation judgments are exactly the equivariant empty-footprint
sections of the underlying linear wand, indexed by the discrete context. -/
def linearSections (B : Type) : (B → (P ⟶ Q)) ≃ Hom (discrete B) (homAlg P Q).A :=
  (Linear.branches (C := Alg A H b) (dataPoint b) (dataColimit b B) P Q).trans
    ((closedEquiv (dataAlg b B) P Q).trans ((adjunction A H b).homEquiv _ _))

end
end Silmaril.SSA.HigherEEC.Structural
