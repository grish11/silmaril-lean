module

public import Silmaril.Semantics.BrookesRA.While.Defs

import Silmaril.Proofs.Semantics.BrookesRA.While.Basic

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.While

open Silmaril.Semantics.While
variable {L V S X Y A G : Type} {M : Model}
  {test : Source.Term L V M S Bool} {body : Action L V M S}

theorem bind_exists {p : Behavior L V M X} {f : X → Behavior L V M Y}
    {g : Nat → X → Behavior L V M Y}
    (h : ∀ x t y, (f x).accepts t y ↔ ∃ n, (g n x).accepts t y)
    (t : Frame L V) (y : Y) :
    (bind p f).accepts t y ↔ ∃ n, (bind p (g n)).accepts t y :=
  Proofs.bind_exists h t y

theorem loop_unfold (s : S) (t : Frame L V) (x : S) :
    (loop test body s).accepts t x ↔
      (branch test (sequence body (loop test body)) ret s).accepts t x :=
  Proofs.loop_unfold s t x

/-- Least pre-fixed point in the pointwise trace inclusion order. -/
theorem loop_least {q : Action L V M S}
    (h : ∀ s, included (branch test (sequence body q) ret s) (q s)) :
    ∀ s, included (loop test body s) (q s) :=
  Proofs.loop_least h

theorem sequential_agrees (act : A → Action L V M S)
    (check : G → Source.Term L V M S Bool) (merge : S → S → S → S) (c : Syntax.Cmd A G) :
    denote act check merge c.toPar =
      Syntax.Cmd.fold ret act sequence (fun g => branch (check g)) (fun g => loop (check g)) c :=
  Proofs.sequential_agrees act check merge c

theorem fragment_agrees {act : A → Action L V M S} {check : G → Source.Term L V M S Bool}
    {merge : S → S → S → S} {c : Syntax.PCmd A G} {p : Source.Term L V M S S}
    (h : Fragment act check merge c p) : denote act check merge c = p :=
  Proofs.fragment_agrees h

end Silmaril.Semantics.BrookesRA.While
