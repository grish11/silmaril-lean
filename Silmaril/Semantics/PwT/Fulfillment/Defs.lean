module

public import Silmaril.Semantics.PwT.Model.Defs

/-! # Reads-from on a fixed PwT result

The Leaky Semicolon, artifact draft, Defs. 5.1–5.2 and Lemma 5.3.
These are constraints on named results. The semantic rules for building
such results and the phantom-event program order are separate.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT.Fulfillment

/-- Write to read. Event names are independent of the support list's positions. -/
abbrev RF := Event → Event → Prop

/-- M7b. Every supported blocker is at or before the source or at or after
the read, in the reflexive closure of the pomset order. -/
def Separated (P : Model) (d e : Event) : Prop :=
  ∀ c ∈ P.events, (P.label c).blocks (P.label e) = true →
    (c = d ∨ P.dep c d) ∨ (e = c ∨ P.dep e c)

/-- The external alternative of Lemma 5.3. No test of thread tags is involved. -/
def External (P : Model) (d e : Event) : Prop :=
  P.dep d e ∧ Separated P d e

/-- All possible MCA1 edges on the given order, with M7a label matching. -/
def Source (P : Model) (d e : Event) : Prop :=
  (P.label d).matchesRead (P.label e) = true ∧ External P d e

/-- M7 through M7b, retained by Def. 5.2. Injectivity means at most
one source per read. This alone does not validate internal fulfillment. -/
structure Common (P : Model) (rf : RF) : Prop where
  support : ∀ {d e}, rf d e → d ∈ P.events ∧ e ∈ P.events
  unique : ∀ {c d e}, rf c e → rf d e → c = d
  matching : ∀ {d e}, rf d e → (P.label d).matchesRead (P.label e) = true
  separated : ∀ {d e}, rf d e → Separated P d e

/-- All of M7 for MCA1, including strict order (M7c). -/
structure M7 (P : Model) (rf : RF) : Prop extends Common P rf where
  ordered : ∀ {d e}, rf d e → P.dep d e

/-- C7 covers every read on the full support. -/
def Covers (P : Model) (rf : RF) : Prop :=
  ∀ e ∈ P.events, (P.label e).isRead = true → ∃ d, rf d e

/-- Coq-profile result completeness (including WF) with the draft's M7 and C7.
This predicate does not assert statement membership in either semantics. -/
structure Complete (P : Model) (rf : RF) : Prop where
  model : P.Complete
  edges : M7 P rf
  covers : Covers P rf

end Silmaril.Semantics.PwT.Fulfillment
