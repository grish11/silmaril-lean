module

public import Silmaril.Semantics.PwT.DraftReadResult.Defs
public import Silmaril.Semantics.PwT.Examples.Defs
public import Silmaril.Semantics.PwT.SelectedCopy.Defs

/-!
# Literal initialization of a named draft READ

The Leaky Semicolon, artifact evaluation draft at
`weakmemory/pwt` revision `db71212434a3d661a882c150458b4337ed68589e`.
We use Fig. 1 S1–S6 with §4.7 and Def. 9.4 at a fixed location.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

namespace DraftRead

/-- Defs. 4.2–4.4 over the domain of a. Model supplies M1, M2 and M6. -/
structure LawsOn (a : DraftRead) (P : Model) : Prop where
  outside : ∀ e ∉ P.events, P.pre e = .ff
  conj : ∀ D p q, a.EquivOn (P.transform D (p.conj q)) ((P.transform D p).conj (P.transform D q))
  disj : ∀ D p q, a.EquivOn (P.transform D (p.disj q)) ((P.transform D p).disj (P.transform D q))
  mono : ∀ D {p q : Formula}, (∀ w, a.InDomain w → p.Holds w → q.Holds w) →
    ∀ w, a.InDomain w → (P.transform D p).Holds w → (P.transform D q).Holds w
  index : ∀ C D, (∀ e, C e → P.support e → D e) →
    ∀ p w, a.InDomain w → (P.transform C p).Holds w → (P.transform D p).Holds w
  term : ∀ w, a.InDomain w → P.termination.Holds w → (P.transform P.support .tt).Holds w

/-- Def. 4.4, including C3 and C5 at every in-domain world. -/
structure CompleteOn (a : DraftRead) (P : Model) : Prop where
  laws : a.LawsOn P
  pre : ∀ e ∈ P.events, ∀ w, a.InDomain w → (P.pre e).Holds w
  term : ∀ w, a.InDomain w → P.termination.Holds w

/-- Def. 9.4 WRITE with a single name, guard tt and matching literal. -/
def initWrite (a : DraftRead) (α : ThreadId) (h : Event) (i : Value) : Model :=
  withOutside (literalWrites [h] α a.x i) .ff

/-- Fig. 1 S3 with §4.7. Unlike seqPre this uses both preconditions
even at a name outside one operand. -/
def seqCondition (P A B : Model) (e : Event) : Formula :=
  let D := if (P.label e).isRead then A.support else fun d => P.dep d e
  (A.pre e).disj (A.transform D (B.pre e))

/-- The named result of x := i followed by r := x. The left operand
is fixed. The right must meet all draft READ laws, including finite X2. -/
structure InitSeq (a : DraftRead) (α : ThreadId) (h : Event) (i : Value) (B P : Model) : Prop where
  inRange : i ∈ a.values
  read : a.Result α B
  union : Union P (a.initWrite α h i) B
  labels : LabelUnion P (a.initWrite α h i) B
  outside : ∀ e ∉ P.events, P.pre e = .ff
  pre : ∀ e, a.EquivOn (P.pre e) (seqCondition P (a.initWrite α h i) B e)
  transform : ∀ D p, a.EquivOn (P.transform D p) (seqFamily (a.initWrite α h i).transform B.transform D p)
  termination : a.EquivOn P.termination
    (seqTerm (a.initWrite α h i).support (a.initWrite α h i).transform
      (a.initWrite α h i).termination B.termination)

/-- Reuse the ordinary builder and restore M3a. Agreement with S3
is proved for this literal left operand. -/
def buildInit (a : DraftRead) (α : ThreadId) (h : Event) (i : Value) (B : Model)
    (edge : Event → Event → Prop) (irr : ∀ e, ¬ edge e e)
    (trans : ∀ {d e f}, edge d e → edge e f → edge d f) : Model :=
  withOutside (buildSeq (a.initWrite α h i) B edge irr trans) .ff

end DraftRead
end Silmaril.Semantics.PwT
