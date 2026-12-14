module

public import Silmaril.Semantics.Pomset.While.Defs
public import Silmaril.Semantics.While.Syntax.Defs

/-! # Shared WHILE folds into concrete pomset languages -/

@[expose] public section

namespace Silmaril.Semantics.Pomset.While.Shared

open Silmaril.Semantics.While.Syntax

universe u v w x

variable {A : Type w} {G : Type x} {L : Type v}

/-- A leaf can denote an entire pomset language. It need not be atomic. -/
def sequential (skip : Language.{u} L) (atom : A → Language.{u} L)
    (guard : G → Bool → Language.{u} L) : Cmd A G → Language.{u} L :=
  Cmd.fold skip atom seq (branch ∘ guard) (loop ∘ guard)

/-- Fork forms disjoint occurrence sets, without assuming independent effects. -/
def parallel (skip : Language.{u} L) (atom : A → Language.{u} L)
    (guard : G → Bool → Language.{u} L) : PCmd A G → Language.{u} L :=
  PCmd.fold skip atom seq (branch ∘ guard) (loop ∘ guard) par

end Silmaril.Semantics.Pomset.While.Shared
