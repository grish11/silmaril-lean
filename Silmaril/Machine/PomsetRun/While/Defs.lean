module

public import Silmaril.Machine.PomsetRun.Defs
public import Silmaril.Semantics.Pomset.While.Defs

/-! # Complete schedules of a pomset language -/

@[expose] public section

namespace Silmaril.Machine.PomsetRun.While

open Semantics.Pomset.While

universe u v w x y

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x}

/-- Retain the finite output and both endpoints of one full schedule. -/
def Finishes (M : Model S A L O) (C : Language.{y} L) (s : S) (os : List O) (t : S) : Prop :=
  ∃ P ∈ C, Accepts M P s os t

/-- Retain the actual steps, including silent ones, and every intermediate state. -/
def RunsForever (M : Model S A L O) (C : Language.{y} L) (a : ℕ → A) (s : ℕ → S) : Prop :=
  ∃ P ∈ C, ∃ e : ℕ ≃ P.E, OmegaRun M P e a s

end Silmaril.Machine.PomsetRun.While
