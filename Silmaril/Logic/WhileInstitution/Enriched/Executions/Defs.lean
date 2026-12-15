module

public import Silmaril.Logic.WhileInstitution.Enriched.Defs
public import Silmaril.Logic.WhileInstitution.Support.Defs

/-! # Interpreting WHILE name questions with syntax and admitted runs -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.Enriched

open Silmaril.Semantics.While

universe w v e o

/-- A run carries its observed shared accesses and contributes a set of
comparison outcomes. A run may contribute no outcomes and still have effects. -/
structure Run (T N : Type) (O : Type o) where
  accesses : Effects.Execution T N
  outcomes : Set O

variable {T N R : Type} {O : Type o}

/-- Relabel resources, keeping events, order, threads and outcomes fixed. -/
def Run.rename (g : N → R) (r : Run T N O) : Run T R O :=
  ⟨r.accesses.rename g, r.outcomes⟩

/-- Interpret syntactic questions by the summary and semantic questions by
the same set of runs that supplies comparison outcomes. -/
def ofRuns {P : Type w} (summary : P → Support.Summary N)
    (runs : P → Set (Run T N O)) : Model P N O where
  outcomes p := {o | ∃ r ∈ runs p, o ∈ r.outcomes}
  names p
    | .occurs => {x | x ∈ Support.support (summary p).accesses}
    | .syntactic k => {x | x ∈ (summary p).accesses k}
    | .warning => {x | (summary p).Warns x}
    | .may k => {x | Effects.May Run.accesses (· ∈ runs p) k x}
    | .must k => {x | Effects.Must Run.accesses (· ∈ runs p) k x}
    | .mayRace => {x | Effects.MayRace Run.accesses (· ∈ runs p) x}

variable {V : Type v} {X : Type e}

/-- Structural support on shared sequential syntax, including extension leaves. -/
abbrev seqModel (extra : X → Support.Occurrences N)
    (runs : Program N V X → Set (Run T N O)) :=
  ofRuns (Support.summarize extra) runs

/-- Structural support with a pair of branch footprints at every explicit fork. -/
abbrev parModel (extra : X → Support.Occurrences N)
    (runs : PProgram N V X → Set (Run T N O)) :=
  ofRuns (Support.summarizePar extra) runs

end Silmaril.Logic.WhileInstitution.Enriched
