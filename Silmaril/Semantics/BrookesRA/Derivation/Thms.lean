module

public import Silmaril.Semantics.BrookesRA.Derivation.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Derivation.Basic

public section

namespace Silmaril.Semantics.BrookesRA.Derivation

open Silmaril.Semantics.While.Syntax
variable {L V A G S X Y : Type} {M : Model}

theorem close_origin {P : Frame L V → Prop} {t : Frame L V} :
    Close M P t ↔ ∃ s, P s ∧ Close M (· = s) t :=
  Proofs.close_origin

theorem bind_iff {P : Behavior L V M X} {f : X → Behavior L V M Y} {u : Frame L V} {y : Y} :
    (bind P f).accepts u y ↔ ∃ s t x, P.accepts s x ∧ (f x).accepts t y ∧ Then M s t u :=
  Proofs.bind_iff

theorem parallel_iff {P : Behavior L V M X} {Q : Behavior L V M Y} {u : Frame L V}
    {x : X} {y : Y} :
    (parallel P Q).accepts u (x, y) ↔ ∃ s t, P.accepts s x ∧ Q.accepts t y ∧ Weave M s t u :=
  Proofs.parallel_iff

variable {act : A → While.Action L V M S} {test : G → Source.Term L V M S Bool}
  {merge : S → S → S → S} {c : PCmd A G} {x y : S} {t : Frame L V}

theorem accepts_of_derives (h : Derives act test merge c x t y) :
    (While.denote act test merge c x).accepts t y :=
  Proofs.accepts_of_derives h

theorem derives_of_accepts (h : (While.denote act test merge c x).accepts t y) :
    Derives act test merge c x t y :=
  Proofs.derives_of_accepts h

/-- Equality at every open trace, input and returned private state. -/
theorem derives_iff : Derives act test merge c x t y ↔
    (While.denote act test merge c x).accepts t y :=
  Proofs.derives_iff

/-- Pointwise replacement of atoms and guards lifts through every source
constructor, including unbounded finite iteration and nested forks. -/
theorem derives_mono {act' : A → While.Action L V M S}
    {test' : G → Source.Term L V M S Bool}
    (atoms : ∀ a s, included (act a s) (act' a s))
    (guards : ∀ g s, included (test g s) (test' g s))
    (h : Derives act test merge c x t y) : Derives act' test' merge c x t y :=
  Proofs.derives_mono atoms guards h

end Silmaril.Semantics.BrookesRA.Derivation
