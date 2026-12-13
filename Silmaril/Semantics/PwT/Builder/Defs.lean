module

public import Silmaril.Semantics.PwT.Sequence.Defs

/-!
# Sequential proposals

Adapted from weakmemory/pwt, SeqBuilder.v (MIT, see `NOTICES/PwT`).
The inputs determine all fields of the source builder. No order or support
check is performed until a proposal is realized by a public pomset.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

/-- Inputs to Coq's `SeqBuilder.t`. The relation can even mention absent names. -/
structure SeqBuilder where
  t ::
  left : Model
  right : Model
  dep : Event → Event → Prop

namespace SeqBuilder

def events (q : SeqBuilder) : List Event := q.left.events ++ q.right.events

def support (q : SeqBuilder) : EventSet := (· ∈ q.events)

def label (q : SeqBuilder) : Event → Action := seqLabel q.left q.right

def pre (q : SeqBuilder) : Event → Formula :=
  seqPre q.left.events q.right.events q.label q.dep q.left.pre q.right.pre q.left.transform

def transform (q : SeqBuilder) : Family := seqFamily q.left.transform q.right.transform

def termination (q : SeqBuilder) : Formula :=
  seqTerm q.left.support q.left.transform q.left.termination q.right.termination

def Consistent (q : SeqBuilder) (p : Formula) : Prop :=
  (p.substERegValList (loadValues q.events q.label)).Satisfiable

def Agree (q : SeqBuilder) : Prop :=
  ∀ e ∈ q.left.events, e ∈ q.right.events → q.left.label e = q.right.label e

/-- The two label equations also give the label union in Coq's `props`. -/
structure Props (q : SeqBuilder) : Prop where
  wfLeft : q.left.WF
  wfRight : q.right.WF
  union : ∀ e, q.support e ↔ q.left.support e ∨ q.right.support e
  labelLeft : ∀ e ∈ q.left.events, q.label e = q.left.label e
  labelRight : ∀ e ∈ q.right.events, q.label e = q.right.label e
  disjoint : ∀ (es ds : List Event) e,
    e ∈ (loadValues (ds.filter fun d => decide (d ∉ es)) q.label).map Prod.fst → e ∉ es
  fullLeft : ∀ p, (q.left.transform q.support p).Equiv (q.left.transform q.left.support p)
  fullRight : ∀ p, (q.right.transform q.support p).Equiv (q.right.transform q.right.support p)

/-- The seven conclusions of `partial_wf`. The family bundles PT and index monotonicity. -/
structure PartialWF (q : SeqBuilder) : Prop where
  family : IsFamily q.support q.transform
  reflects : ∀ D p, q.Consistent (q.transform D p) → q.Consistent p
  external : ∀ e ∉ q.events, ∀ v D p,
    ((q.transform D p).substERegVal e v).Equiv (q.transform D (p.substERegVal e v))
  term : q.termination.Entails (q.transform q.support .tt)
  outsideLabel : ∀ e ∉ q.events, q.label e = Action.defaultAction
  outsidePre : ∀ e ∉ q.events, (q.pre e).Equiv .tt

/-- Conditions for exact representation of the proposed relation. -/
structure IsOrder (q : SeqBuilder) : Prop where
  irrefl : ∀ e, ¬ q.dep e e
  trans : ∀ {a b c}, q.dep a b → q.dep b c → q.dep a c
  supported : ∀ {d e}, q.dep d e → d ∈ q.events ∧ e ∈ q.events

/-- Exact field agreement, including list multiplicity and formula syntax. -/
structure Realizes (q : SeqBuilder) (P : Model) : Prop where
  events : P.events = q.events
  label : P.label = q.label
  dep : P.dep = q.dep
  pre : P.pre = q.pre
  transform : P.transform = q.transform
  termination : P.termination = q.termination

def realize (q : SeqBuilder) (h : q.IsOrder) : Model :=
  buildSeq q.left q.right q.dep h.irrefl h.trans

/-- Both orders must be preserved and reflected on their respective names. -/
structure Compatible (q : SeqBuilder) : Prop where
  agree : q.Agree
  left : ∀ d ∈ q.left.events, ∀ e ∈ q.left.events, q.dep d e ↔ q.left.dep d e
  right : ∀ d ∈ q.right.events, ∀ e ∈ q.right.events, q.dep d e ↔ q.right.dep d e

end SeqBuilder
end Silmaril.Semantics.PwT
