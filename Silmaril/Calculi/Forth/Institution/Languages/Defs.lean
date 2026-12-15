module

public import Silmaril.Calculi.Forth.Institution.Thms
public import Silmaril.Calculi.Forth.Languages.Thms

/-! # Changing concrete Forth presentations and hiding native instructions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Alphabet

variable {X Y : Alphabet}

/-- Change the concrete target, retaining the public signature. This is
covariant in the target, whereas reduct is contravariant in the public alphabet. -/
def Model.retarget {T U : Type*} {sig : T → Alphabet} {sig' : U → Alphabet}
    (M : Model X sig) (t : U) (f : sig M.target ⟶ sig' t) : Model X sig' :=
  ⟨t, M.names ≫ f⟩

theorem Model.retarget_reduct {T U : Type*} {sig : T → Alphabet} {sig' : U → Alphabet}
    (σ : X ⟶ Y) (M : Model Y sig) (t : U) (f : sig M.target ⟶ sig' t) :
    (M.retarget t f).reduct σ = (M.reduct σ).retarget (sig' := sig') t f := rfl

def encode (f : X ⟶ Y) : List X.Atom × Outcome X.Atom → List Y.Atom × Outcome Y.Atom :=
  Prod.map (List.map f.atom) (mapOutcome f)

/-- Expand each explicit word to a literal or a dictionary call. -/
def hidden {X : Alphabet} (ws : List X.Word) : List (Presentation.namedSig X).Word :=
  (Presentation.nameCode ws).map NamedWord.lower

theorem hidden_append (f g : List X.Word) : hidden (f ++ g) = hidden f ++ hidden g := by
  simp only [hidden, Presentation.nameCode, List.map_append]

def hide (X : Alphabet) : Programs X ⥤ Programs (Presentation.namedSig X) :=
  interpret X .stack (fun ws => arrow (hidden ws)) rfl hidden_append

def Model.hidden (M : Model X Presentation.sig) :
    Model (Presentation.namedSig X) Presentation.sig :=
  ⟨M.target.named.model, Presentation.nameMap M.names⟩

end Silmaril.Calculi.Forth.Institution
