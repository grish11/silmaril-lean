module

public import Silmaril.Semantics.Pomset.Defs
public import Silmaril.Semantics.PwT.Defs

/-!
# Finite, named pomsets with predicate transformers

Adapted from weakmemory/pwt, Pomset.v (MIT, see `NOTICES/PwT`).
The public `Pomset` owns the carrier, strict order and labels. The support list
is retained for formula folds. Repeated names denote the same occurrence.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

abbrev Occurrence (es : List Event) := {e : Event // e ∈ es}

/-- The structural part of Coq's well-formedness is enforced by construction. -/
structure Model where
  events : List Event
  core : Pomset.{0} Action
  index : Occurrence events ≃ core.E
  pre : Event → Formula
  transform : Family
  termination : Formula

/-- Coq's θ for any event list and total labelling. Order and duplicates are retained. -/
def loadValues (es : List Event) (lbl : Event → Action) : List (Event × Value) :=
  es.flatMap fun e =>
    match (lbl e).label with
    | .load _ _ _ v => [(e, v)]
    | _ => []

namespace Model

def support (P : Model) : EventSet := (· ∈ P.events)

def label (P : Model) (e : Event) : Action :=
  if h : e ∈ P.events then P.core.label (P.index ⟨e, h⟩) else Action.defaultAction

def dep (P : Model) (d e : Event) : Prop :=
  ∃ (hd : d ∈ P.events) (he : e ∈ P.events), P.core.lt (P.index ⟨d, hd⟩) (P.index ⟨e, he⟩)

/-- Restrict total labels and a strict relation to the listed IDs. -/
def ofNamed (es : List Event) (lbl : Event → Action) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c)
    (k : Event → Formula) (T : Family) (t : Formula) : Model where
  events := es
  core := { E := Occurrence es
            lt := fun d e => edge d.val e.val
            lt_irrefl := fun e => irr e.val
            lt_trans := fun ab bc => trans ab bc
            label := fun e => lbl e.val }
  index := Equiv.refl _
  pre := k
  transform := T
  termination := t

/-- Equivalence keeps event IDs fixed, ignores list order and multiplicity,
and compares logical fields up to equivalence at every world. -/
structure Equivalent (P Q : Model) : Prop where
  events : ∀ e, e ∈ P.events ↔ e ∈ Q.events
  label : ∀ e, P.label e = Q.label e
  pre : ∀ e, (P.pre e).Equiv (Q.pre e)
  transform : ∀ D p, (P.transform D p).Equiv (Q.transform D p)
  termination : P.termination.Equiv Q.termination
  dep : ∀ d e, P.dep d e ↔ Q.dep d e

def theta (P : Model) : List (Event × Value) := loadValues P.events P.label

def Agrees (P : Model) (w : World) : Prop :=
  ∀ e v, (e, v) ∈ P.theta → w.ereg e = v

/-- Label consistency in the Coq substitution presentation. -/
def Consistent (P : Model) (p : Formula) : Prop :=
  (p.substERegValList P.theta).Satisfiable

def enabled (P : Model) : Formula := Formula.disjList (P.events.map P.pre)

structure WF (P : Model) : Prop where
  family : IsFamily P.support P.transform
  reflects : ∀ D p, P.Consistent (P.transform D p) → P.Consistent p
  external : ∀ e ∉ P.events, ∀ v D p,
    ((P.transform D p).substERegVal e v).Equiv (P.transform D (p.substERegVal e v))
  term : P.termination.Entails (P.transform P.support .tt)
  outside : ∀ e ∉ P.events, (P.pre e).Equiv .tt

structure Complete (P : Model) : Prop where
  wf : P.WF
  pre : ∀ e ∈ P.events, (P.pre e).Tautology
  term : P.termination.Tautology

/-- Empty pomset used for skip. -/
def init : Model :=
  ofNamed [] (fun _ => Action.defaultAction) (fun _ _ => False)
    (fun _ h => h) (fun h _ => h) (fun _ => .tt) (fun _ p => p) .tt

/-- Coq's local register initializer has false termination. -/
def localInit (rs : List Reg) : Model :=
  { init with
    transform := fun _ p => rs.foldl (fun q r => q.substReg r (.val 0)) p
    termination := .ff }

end Model
end Silmaril.Semantics.PwT
