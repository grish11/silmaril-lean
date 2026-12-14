module

public import Silmaril.Semantics.Pomset.While.Shared.Defs
public import Silmaril.Semantics.While.Syntax.Thms

/-! # Inclusion and change of WHILE alphabets -/

public section

namespace Silmaril.Semantics.Pomset.While.Shared

open Silmaril.Semantics.While.Syntax

universe u v w x y z

variable {L : Type v} {A : Type w} {G : Type x} {B : Type y} {H : Type z}
variable (skip : Language.{u} L) (atom : A → Language.{u} L) (guard : G → Bool → Language.{u} L)

theorem parallel_toPar (p : Cmd A G) :
    parallel skip atom guard p.toPar = sequential skip atom guard p :=
  Cmd.fold_toPar skip atom seq (branch ∘ guard) (loop ∘ guard) par p

theorem sequential_map (f : B → A) (g : H → G) (p : Cmd B H) :
    sequential skip atom guard (p.map f g) = sequential skip (atom ∘ f) (guard ∘ g) p :=
  Cmd.fold_map f g skip atom seq (branch ∘ guard) (loop ∘ guard) p

theorem parallel_map (f : B → A) (g : H → G) (p : PCmd B H) :
    parallel skip atom guard (p.map f g) = parallel skip (atom ∘ f) (guard ∘ g) p :=
  PCmd.fold_map f g skip atom seq (branch ∘ guard) (loop ∘ guard) par p

end Silmaril.Semantics.Pomset.While.Shared
