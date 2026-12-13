module

public import Silmaril.Semantics.PwT.DraftAssoc.Defs

/-!
# Sets of named results for relaxed reads and literal stores

The Leaky Semicolon, artifact evaluation draft at
`weakmemory/pwt` revision `db71212434a3d661a882c150458b4337ed68589e`.
These are the fixed-location Def. 9.4 leaves and the existential
lifting in Fig. 1. There is no general statement interpreter.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

namespace DraftRead

/-- Only the value domain is fixed by a. All name, value, guard,
order and logical-field witnesses of the relaxed read may vary. -/
def Reads (a : DraftRead) (α : ThreadId) (r : Reg) (x : Loc) (P : Model) : Prop :=
  ∃ b : DraftRead, (∀ z, z ∈ b.values ↔ z ∈ a.values) ∧
    b.r = r ∧ b.x = x ∧ b.mode = .relaxed ∧ b.Result α P

/-- W1–W6 for a relaxed literal store. W1 tests preconditions.
The label need not match the literal when the precondition is false. -/
def Stores (a : DraftRead) (α : ThreadId) (x : Loc) (i : Value) (P : Model) : Prop :=
  i ∈ a.values ∧ a.LawsOn P ∧
  ∃ (v : Event → Value) (g : Event → Formula),
    (∀ e ∈ P.events, v e ∈ a.values) ∧
    (∀ w, a.InDomain w → ∀ d ∈ P.events, ∀ e ∈ P.events,
      (P.pre d).Holds w → (P.pre e).Holds w → d = e) ∧
    (∀ e ∈ P.events, P.label e = ⟨.store .plain .relaxed x (v e), α⟩) ∧
    (∀ e ∈ P.events, a.EquivOn (P.pre e) ((g e).conj (.eqEE (.val i) (.val (v e))))) ∧
    (∀ D p, a.EquivOn (P.transform D p) (writePT x (.val i) P.enabled p)) ∧
    a.EquivOn P.termination P.enabled ∧ (∀ e ∈ P.events, (g e).usedERegs = [])

/-- Lift the chosen binary judgment to sets of models. The choice
between SeqOn and SeqTotal stays explicit at every application. -/
def seqSet (seq : Model → Model → Model → Prop) (X Y : Model → Prop) (P : Model) : Prop :=
  ∃ A B, X A ∧ Y B ∧ seq P A B

end DraftRead
end Silmaril.Semantics.PwT
