module

public import Silmaril.Semantics.PwT.DraftSequence.Defs
public import Silmaril.Semantics.PwT.Model.Thms

/-! # Phantom provenance and extraction on finite named results

The Leaky Semicolon, artifact draft, Defs. 7.1 and 7.3.
Only the value domain of the DraftRead parameter is used.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT.Fulfillment.Extraction

def Taut (a : DraftRead) (p : Formula) : Prop :=
  ∀ w, a.InDomain w → p.Holds w

/-- Simple names have no distinct preimage. This includes phantoms. -/
def Simple (P : Model) (π : Event → Event) (e : Event) : Prop :=
  e ∈ P.events ∧ ∀ d ∈ P.events, π d = e → d = e

/-- A supplied Def. 7.1 witness. M8a preserves the entire tagged action.
We store the strict part of M9. Its reflexive closure is on simple names. -/
structure Presentation (a : DraftRead) (P : Model) where
  laws : a.LawsOn P
  merge : Event → Event
  supported : ∀ e ∈ P.events, merge e ∈ P.events
  idem : ∀ e ∈ P.events, merge (merge e) = merge e
  label : ∀ e ∈ P.events, P.label e = P.label (merge e)
  m8b : ∀ e ∈ P.events, ¬ Simple P merge e → ∀ w, a.InDomain w → (P.pre e).Holds w →
    ∃ c ∈ P.events, merge c = e ∧ c ≠ e ∧ (P.pre c).Holds w
  po : Event → Event → Prop
  simple : ∀ {d e}, po d e → Simple P merge d ∧ Simple P merge e
  irrefl : ∀ e, ¬ po e e
  trans : ∀ {d e f}, po d e → po e f → po d f

namespace Presentation

variable {a : DraftRead} {P : Model} (F : Presentation a P)

def Real (e : Event) : Prop := e ∈ P.events ∧ F.merge e = e

def Phantom (e : Event) : Prop := e ∈ P.events ∧ F.merge e ≠ e

def Compound (e : Event) : Prop := e ∈ P.events ∧ ¬ Simple P F.merge e

/-- C3 quantifies only over real events. C5 is unchanged. -/
def Complete : Prop := (∀ e, F.Real e → Taut a (P.pre e)) ∧ Taut a P.termination

/-- Def. 7.3 retains names, including distinct copies of the same action. -/
def Keep (e : Event) : Prop := Simple P F.merge e ∧ Taut a (P.pre e)

/-- Enumerate the retained support given a tautology test. See `mem_names`
for the required correctness certificate. Repetitions denote one name. -/
def names (test : Event → Bool) : List Event :=
  P.events.filter fun e => test e && P.events.all fun d => F.merge d != e || d == e

/-- The candidate's dependency pomset. Restrict the full strict order. -/
def extract : Pomset.{0} Action where
  E := {e : Event // F.Keep e}
  lt d e := P.dep d.val e.val
  lt_irrefl e := dep_irrefl P e.val
  lt_trans := dep_trans P
  label e := P.label e.val

/-- Program order on the very same occurrences. -/
def program : Pomset.{0} Action :=
  { F.extract with
    lt := fun d e => F.po d.val e.val
    lt_irrefl := fun e => F.irrefl e.val
    lt_trans := F.trans }

/-- Ordinary merged events with their original names, actions and dependencies. -/
def realCore : Pomset.{0} Action where
  E := {e : Event // F.Real e}
  lt d e := P.dep d.val e.val
  lt_irrefl e := dep_irrefl P e.val
  lt_trans := dep_trans P
  label e := P.label e.val

/-- Provenance is separate from both the extracted name and its action. -/
def origin (e : F.extract.E) : F.realCore.E :=
  ⟨F.merge e.val, F.supported e.val e.property.1.1, F.idem e.val e.property.1.1⟩

/-- Lemma 7.2, construction item 6. Stronger than Def. 7.1 alone. -/
def Pullback : Prop :=
  ∀ d ∈ P.events, ∀ e ∈ P.events, P.dep d e ↔ P.dep (F.merge d) (F.merge e)

/-- Optional single-thread ownership along program order. -/
def ThreadLocal : Prop :=
  ∀ {d e}, F.po d e → (P.label d).thread = (P.label e).thread

/-- The uniform witness asserted by Lemma 7.4, stronger than M8b. -/
def Uniform : Prop :=
  ∀ e, F.Compound e → ∃ c, F.Phantom c ∧ F.merge c = e ∧ Taut a (P.pre c)

end Presentation
end Silmaril.Semantics.PwT.Fulfillment.Extraction
