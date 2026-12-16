module

public import Silmaril.SSA.NominalResumptions.HeadSum
public import Silmaril.SSA.NominalResumptions.Extensive
public import Silmaril.SSA.NominalResumptions.Final
public import Silmaril.Semantics.Calco2019.ExceptionResumption.Restricted.Thms
import Silmaril.Proofs.SSA.NominalResumptions.HeadSum

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open Calco2019
variable {A : Type} [DecidableEq A] (Fml X Y : NomSet A)

theorem joinHeads_bijective : Function.Bijective (joinHeads Fml X Y) :=
  Proofs.joinHeads_bijective Fml X Y

theorem joinHeads_natural {Z : NomSet A} (f : Y ⟶ Z) :
    (sums A).map (𝟙 X) ((nodes Fml).map f) ≫ joinHeads Fml X Z =
      joinHeads Fml X Y ≫ (heads Fml X).map f :=
  Proofs.joinHeads_natural Fml X Y f

noncomputable def headIso : sum X ((nodes Fml).obj Y) ≅ (heads Fml X).obj Y :=
  HeapAccessible.bijection _ (joinHeads_bijective Fml X Y)

/-- The CALCO parameter varies continuations and keeps the result type fixed. -/
noncomputable abbrev params (T : Total A) :=
  (Exception.parametrizedElgot T.obj (nodes Fml)).toParametrizedMonad

/-- Identify the categorical exception parameter with the supported polynomial. -/
noncomputable def parameterIso (T : Total A) :
    (params Fml T).parameter X ≅ heads Fml X ⋙ T.obj.monad.toFunctor :=
  NatIso.ofComponents (fun Y => T.obj.monad.toFunctor.mapIso (headIso Fml X Y))
    (fun {Y Z} f => by
      change T.obj.monad.map _ ≫ T.obj.monad.map _ = T.obj.monad.map _ ≫ T.obj.monad.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg T.obj.monad.map (joinHeads_natural Fml X Y f))

/-- Chosen final coalgebras at every result object. -/
abbrev Resumptions (T : Total A) := FinalResumptions (params Fml T)

variable [Infinite A] {T : Total A}

theorem Display.parameter_final (E : Display T.obj.monad.toFunctor) :
    HasTerminal (Endofunctor.Coalgebra ((params Fml T).parameter X)) :=
  ((E.encoding Fml X).ofIso (parameterIso Fml X T)).hasTerminal

/-- The bounded display is a sufficient criterion, independent of iteration. -/
noncomputable def Display.resumptions (E : Display T.obj.monad.toFunctor) :
    Resumptions Fml T :=
  letI := E.parameter_final Fml
  ⟨fun X => ⊤_ (Endofunctor.Coalgebra ((params Fml T).parameter X)), fun _ => terminalIsTerminal⟩

end Silmaril.SSA.NominalResumptions
