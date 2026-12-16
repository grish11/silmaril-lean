module

public import Silmaril.SSA.NominalResumptions.Layer
public import Silmaril.SSA.NominalResumptions.Partiality
public import Silmaril.Semantics.Calco2019.Maybe.Resumption.Thms
import Silmaril.Proofs.SSA.NominalResumptions.Partiality

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open Calco2019

variable (A : Type) [DecidableEq A]

/-- Forget the iteration and monad structure, keeping the underlying
endofunctor and natural transformations. -/
def underlying : Total A ⥤ (NomSet A ⥤ NomSet A) where
  obj T := T.obj.monad.toFunctor
  map f := f.hom.hom.toNatTrans

namespace Partiality

variable {A} [Infinite A] {X Y : NomSet A}

theorem read_injective : Function.Injective (read (X := X)) :=
  Proofs.partial_inj

theorem read_natural (f : X ⟶ Y) (z : (partiality A).obj.monad.obj X) :
    read ((partiality A).obj.monad.map f z) = ResumptionModel.mapObs (arrow f) (read z) :=
  Proofs.partial_natural f z

theorem read_bound (z : (partiality A).obj.monad.obj X) :
    ResumptionModel.Bounded Unit (read z).ex :=
  Proofs.partial_bound z

end Partiality

/-- A bounded base with lawful complete Elgot iteration exists. -/
def partialityDisplay [Infinite A] : Display ((underlying A).obj (partiality A)) where
  tests := Partiality.tests A
  read z _ := Partiality.read z
  injective h := Partiality.read_injective (congrFun h ())
  natural f z _ := Partiality.read_natural f z
  bound z _ := Partiality.read_bound z

variable {A} {Fml : NomSet A} {T : Total A} (R : Resumptions Fml T)

/-- Free extension of the base by the supported thread operations. -/
noncomputable def extend : Total A :=
  ⟨(Exception.parametrizedElgot T.obj (nodes Fml)).resumptionElgotMonad R,
    Exception.resumption_isElgot T.obj (nodes Fml) R T.property⟩

noncomputable def embed : T ⟶ extend R :=
  ObjectProperty.homMk (Exception.baseEmbedding T.obj (nodes Fml) R)

noncomputable def step : nodes Fml ⟶ (underlying A).obj (extend R) :=
  Exception.suspension T.obj (nodes Fml) R

/-- The embedding tags base results as immediate returns. -/
theorem embed_out (X : NomSet A) :
    ((underlying A).map (embed R)).app X ≫ R.out X =
      T.obj.monad.map (left (Y := (nodes Fml).obj (R.obj X))) :=
  (congrArg (· ≫ R.out X) (Exception.baseEmbedding_app T.obj (nodes Fml) R X)).trans
    (Exception.liftBase_out T.obj (nodes Fml) R X)

/-- A suspension wraps every continuation in a return and emits one node. -/
theorem step_out (X : NomSet A) :
    (step R).app X ≫ R.out X =
      (nodes Fml).map (R.unit X) ≫ right ≫ T.obj.monad.η.app (sum X ((nodes Fml).obj (R.obj X))) :=
  (congrArg (· ≫ R.out X) (Exception.suspension_app T.obj (nodes Fml) R X)).trans
    (Exception.liftStep_out T.obj (nodes Fml) R X)

variable [Infinite A] (Fml)

/-- Final coalgebras of Y ↦ (X + N Y) + 1, with no assumptions on a segment base. -/
noncomputable def freeResumptions : Resumptions Fml (partiality A) :=
  Display.resumptions Fml (partialityDisplay A)

noncomputable def free : Total A := extend (freeResumptions Fml)

noncomputable def generator : nodes Fml ⟶ (underlying A).obj (free Fml) :=
  step (freeResumptions Fml)

/-- Freeness among complete Elgot monads, for every natural interpretation. -/
theorem freeOn (S : Total A) (σ : nodes Fml ⟶ (underlying A).obj S) :
    ∃! k : free Fml ⟶ S, generator Fml ≫ (underlying A).map k = σ := by
  have := (initialEmpty A).hasInitial
  exact Maybe.resumption_freeOn (partiality A).property (freeResumptions Fml)
    (initialPartiality A) S σ

variable {Fml}

/-- The map from the free node monad is determined by a single suspension. -/
noncomputable def insertNodes : free Fml ⟶ extend R :=
  (freeOn Fml (extend R) (step R)).choose

theorem generator_insertNodes :
    generator Fml ≫ (underlying A).map (insertNodes R) = step R :=
  (freeOn Fml (extend R) (step R)).choose_spec.1

end Silmaril.SSA.NominalResumptions
