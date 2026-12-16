module

public import Silmaril.SSA.NominalResumptions.Terminal
public import Silmaril.SSA.NominalResumptions.Coproduct

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

variable {A : Type} [DecidableEq A] (Fml X : NomSet A)

theorem heads_accessible : (heads Fml X).IsAccessible.{0} := by
  obtain ⟨κ, hk, h⟩ := HasCardinalLT.exists_regular_cardinal.{0} (FinPerm A ⊕ Responses A)
  have := Fact.mk hk
  obtain ⟨a, r⟩ := (hasCardinalLT_sum_iff _ _ κ hk.aleph0_le).mp h
  exact ⟨κ, inferInstance, heads_accessibleAt Fml X a r⟩

variable (T : Total A) [T.obj.monad.toFunctor.IsAccessible.{0}]

theorem parameter_accessible : ((params Fml T).parameter X).IsAccessible.{0} := by
  have := heads_accessible Fml X
  obtain ⟨κ, _, _⟩ := Functor.IsAccessible.exists_cardinal (heads Fml X ⋙ T.obj.monad.toFunctor)
  exact ⟨κ, inferInstance, Functor.isCardinalAccessible_of_natIso (parameterIso Fml X T).symm κ⟩

variable [Infinite A]

theorem parameter_final :
    HasTerminal (Endofunctor.Coalgebra ((params Fml T).parameter X)) :=
  haveI := parameter_accessible Fml X T
  accessible_hasTerminal _

/-- Accessibility alone supplies the final coalgebras for a lawful base. -/
noncomputable def accessibleResumptions : Resumptions Fml T :=
  letI (X : NomSet A) := parameter_final Fml X T
  ⟨fun X => ⊤_ (Endofunctor.Coalgebra ((params Fml T).parameter X)), fun _ => terminalIsTerminal⟩

/-- The free extension of any accessible complete Elgot base is its
coproduct with the free complete Elgot monad on thread nodes. -/
theorem accessible_hasBinaryCoproduct : HasBinaryCoproduct T (free Fml) :=
  HasColimit.mk ⟨_, coproduct (accessibleResumptions Fml T)⟩

end Silmaril.SSA.NominalResumptions
