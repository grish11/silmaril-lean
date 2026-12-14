module

public import Silmaril.Calculi.Forth.Institution.Thms
public import Silmaril.Calculi.Forth.Effects.Thms

/-! # Observations of independent, possibly nondeterministic Forth executions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Effects

/-- The concrete part of a model. The specification can offer zero or
more replies and can update the external world even on failure. -/
structure System where
  sig : Alphabet
  World : Type
  rules : Rules sig.Atom sig.Name sig.Op
  spec : PrimSpec sig.Atom sig.Op World

abbrev System.Store (t : System) := Effects.Store t.sig.Atom t.World
abbrev System.Reply (t : System) := Effects.Reply t.sig.Atom t.World

def System.start (t : System) (ws : List t.sig.Word) (st : t.Store) :=
  Config.start ws st.stack st.world

/-- Finite may semantics with the complete input and terminal observation. -/
def finite : Observation System.sig where
  Result t := t.Store × t.Reply
  behavior t ws := {io | Exec t.rules t.spec (t.start ws io.1) io.2}

def finiteInstitution := finite.institution

/-- A relation on observations can restrict admissible inputs, hide
intermediate state or decode selected outputs of a compiled program. -/
def Observation.project {T : Type*} {sig : T → Alphabet} (B : Observation sig)
    {O : T → Type*} (view : ∀ t, B.Result t → O t → Prop) : Observation sig where
  Result := O
  behavior t ws := {o | ∃ r ∈ B.behavior t ws, view t r o}

/-- Consider any initial world. Retain only the input stack and the
success stack or error tag of the original Forth observer. -/
def stackOnly : Observation System.sig :=
  finite.project (O := fun t => List t.sig.Atom × Outcome t.sig.Atom)
    (fun _ io out => (io.1.stack, io.2.outcome) = out)

/-- The original machine with a trivial world. -/
def System.ofPresentation (t : Presentation) : System :=
  ⟨t.sig, Unit, .ofMachine t.machine, graph (pureHandler t.machine)⟩

def Model.lift {X : Alphabet} (M : Model X Presentation.sig) : Model X System.sig :=
  ⟨.ofPresentation M.target, M.names⟩

end Silmaril.Calculi.Forth.Institution
