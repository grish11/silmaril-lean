module

public import Silmaril.Semantics.BrookesRA.Profile.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Profile.Basic

public section

namespace Silmaril.Semantics.BrookesRA.Profile

open Derivation
variable {L V X Y S A G : Type} {M : Model}

/-- Generating edits can change messages and views, but never word length. -/
theorem generating_length {s t : Frame L V} (h : Generating s t) :
    s.word.length = t.word.length :=
  Proofs.generating_length h

theorem return_length {x y : X} {t : Frame L V} (m : M = .null ∨ M = .generating)
    (h : (ret (M := M) x).accepts t y) : t.word.length = 1 :=
  Proofs.return_length m h

/-- One counterexample to both neutrality laws of N and G (Table 1). -/
theorem neutrality_fails {a : View L} {μ : Memory L V} (h : Initial a μ)
    (m : M = .null ∨ M = .generating) (x : X) :
    bind (ret (L := L) (V := V) (M := M) x) ret ≠ ret x :=
  Proofs.neutrality_fails h m x

theorem then_abstract {s t u : Frame L V} (h : Then .concrete s t u) :
    Then .abstract s t u :=
  Proofs.then_abstract h

theorem weave_abstract {s t u : Frame L V} (h : Weave .concrete s t u) :
    Weave .abstract s t u :=
  Proofs.weave_abstract h

theorem bind_abstract {p : Behavior L V .concrete X} {q : Behavior L V .abstract X}
    {f : X → Behavior L V .concrete Y} {g : X → Behavior L V .abstract Y}
    (h : abstracts p q) (k : ∀ x, abstracts (f x) (g x)) : abstracts (bind p f) (bind q g) :=
  Proofs.bind_abstract h k

theorem derives_abstract {act : A → While.Action L V .concrete S}
    {act' : A → While.Action L V .abstract S}
    {test : G → Source.Term L V .concrete S Bool}
    {test' : G → Source.Term L V .abstract S Bool}
    {merge : S → S → S → S} {c : Silmaril.Semantics.While.Syntax.PCmd A G}
    {x y : S} {t : Frame L V}
    (atoms : ∀ a s, abstracts (act a s) (act' a s))
    (guards : ∀ g s, abstracts (test g s) (test' g s))
    (h : Derives act test merge c x t y) : Derives act' test' merge c x t y :=
  Proofs.derives_abstract atoms guards h

theorem ret_abstract (x : X) : abstracts (ret (L := L) (V := V) x) (ret x) :=
  Proofs.ret_abstract x

theorem rmw_abstract [Countable V] (l : L) (φ : V → Option V) :
    abstracts (rmw l φ) (rmw l φ) :=
  Proofs.rmw_abstract l φ

theorem binary_abstract {p q : Behavior L V .concrete X} {r s : Behavior L V .abstract X}
    (op : X → X → Y) (hp : abstracts p r) (hq : abstracts q s) :
    abstracts (While.binary op p q) (While.binary op r s) :=
  Proofs.binary_abstract op hp hq

theorem value_abstract [Countable V] (e : Silmaril.Semantics.While.VExpr L V) :
    abstracts (While.value e) (While.value e) :=
  Proofs.value_abstract e

theorem guard_abstract [Countable V] (e : Silmaril.Semantics.While.BExpr L V) :
    abstracts (While.guard e) (While.guard e) :=
  Proofs.guard_abstract e

variable [Countable V] {f : X → Behavior L V .concrete Unit} {g : X → Behavior L V .abstract Unit}

theorem program_abstract (ext : ∀ a, abstracts (f a) (g a))
    (c : Silmaril.Semantics.While.PProgram L V X) :
    abstracts (While.program f c) (While.program g c) :=
  Proofs.program_abstract ext c

theorem readsAfter_abstract (ext : ∀ a, abstracts (f a) (g a))
    {c : Silmaril.Semantics.While.PProgram L V X} {l : L} {a : View L} {μ : Memory L V} {x : V}
    (h : While.readsAfter f c l a μ x) : While.readsAfter g c l a μ x :=
  Proofs.readsAfter_abstract ext h

end Silmaril.Semantics.BrookesRA.Profile
