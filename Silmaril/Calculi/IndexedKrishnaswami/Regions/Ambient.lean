module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Validation

/-! # Comparisons with all first-order interfaces of the generated vocabulary -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Ambient

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.MLIR.Institution (Model Equation reductFunctor)
open Silmaril.MLIRSSA (Backend)

variable {S T : Vocabulary}

/-- All interfaces, including function-valued inputs and outputs.
Only the interpretation of the generated primitives is fixed. -/
def room (S : Vocabulary) : Room.{0,1,1} where
  Sen := Equation (target S)
  Mod := Cat.of (Discrete (Model S))
  Sat M e := e.Holds (standard M.as)

theorem satisfaction (f : S ⟶ T) (M : Model T) (e : Equation (target S)) :
    (e.map (rename f)).Holds (standard M) ↔ e.Holds (standard (M.reduct f)) := by
  rw [standard_reduct]
  exact Silmaril.MLIR.Institution.satisfaction _ _ _

def institution : Vocabulary ⥤ Room.{0,1,1} where
  obj := room
  map f := ⟨Equation.map (signatures.map f), reductFunctor f, fun M => satisfaction f M.as⟩
  map_id S := Room.hom_ext (funext fun e =>
    (congrArg e.map (signatures.map_id S)).trans (Equation.map_id e))
    (Silmaril.MLIR.Institution.reductFunctor_id S)
  map_comp f g := Room.hom_ext (funext fun e =>
    (congrArg e.map (signatures.map_comp f g)).trans (Equation.map_comp _ _ e))
    (Silmaril.MLIR.Institution.reductFunctor_comp f g)

/-- Include the source equations in the larger sentence language. -/
def compile : Silmaril.MLIR.Institution.institution (withRegions := true) ⟶ institution where
  app _ := ⟨equation, 𝟭 _, fun M => Regions.satisfaction M.as⟩
  naturality _ _ f := Room.hom_ext (funext fun e => (equation_map f e).symm) rfl

/-- Restrict the arbitrary first-order models, retaining every sentence. -/
def restrictModels :
    signatures ⋙ Silmaril.MLIR.Institution.institution (withRegions := false) ⟶ institution where
  app S := ⟨id, Discrete.functor (fun M : Model S => Discrete.mk (standard M)), fun _ _ => Iff.rfl⟩
  naturality _ T f := Room.hom_ext rfl (CategoryTheory.Functor.ext (fun (M : Discrete (Model T)) =>
    congrArg Discrete.mk (standard_reduct f M.as).symm))

/-- A morphism to the unrestricted first-order institution along the
signature compiler. Its models go forward by the standard interpretation. -/
def morphism :
    Inst.Hom ⟨_, institution⟩ ⟨_, Silmaril.MLIR.Institution.institution (withRegions := false)⟩ :=
  ⟨signatures, restrictModels⟩

noncomputable def fromImage (b : Presentation) : b.institution ⟶ institution :=
  b.iso.inv ≫ compile

/-- Compare to the existing regionless SSA institution over *all*
regionless signatures without asserting an inverse on arbitrary models. -/
noncomputable def toBinary (b : Backend) : Inst.Hom ⟨_, institution⟩ ⟨_, b.institution⟩ :=
  ⟨signatures, CategoryTheory.Functor.whiskerLeft signatures b.iso.inv ≫ restrictModels⟩

noncomputable def toIndexed (d : Dialect) : Inst.Hom ⟨_, institution⟩ ⟨_, MLIR.institution d⟩ :=
  ⟨signatures, CategoryTheory.Functor.whiskerLeft signatures (MLIR.mlirIso d).inv ≫ restrictModels⟩

end SSA.Indexed.MLIR.Regions.Ambient
