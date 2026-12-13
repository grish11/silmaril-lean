module

public import Silmaril.Semantics.PwT.DraftReadResult.Defs
public import Silmaril.Semantics.PwT.Builder.Defs

/-!
# Finite-domain sequential composition of named draft results

The Leaky Semicolon, artifact evaluation draft at
`weakmemory/pwt` revision `db71212434a3d661a882c150458b4337ed68589e`.
Defs. 4.2–4.4, Fig. 1, §4.7 and App. A.3.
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

/-- Fig. 1 S3 with §4.7. Unlike seqPre this uses both preconditions
even at a name outside one operand. -/
def seqCondition (P A B : Model) (e : Event) : Formula :=
  let D := if (P.label e).isRead then A.support else fun d => P.dep d e
  (A.pre e).disj (A.transform D (B.pre e))

/-- Fig. 1 S1–S6, with §4.7's label test on the result carrier.
Outside the carrier M3a applies. The stronger equation at every
name is characterized separately. Only the value domain of a is used. -/
structure SeqOn (a : DraftRead) (P A B : Model) : Prop where
  left : a.LawsOn A
  right : a.LawsOn B
  union : Union P A B
  labels : LabelUnion P A B
  outside : ∀ e ∉ P.events, P.pre e = .ff
  pre : ∀ e ∈ P.events, a.EquivOn (P.pre e) (seqCondition P A B e)
  transform : ∀ D p, a.EquivOn (P.transform D p) (seqFamily A.transform B.transform D p)
  termination : a.EquivOn P.termination (seqTerm A.support A.transform A.termination B.termination)

/-- Keep the ordinary builder's projections, S4 and S5. S3 retains
the transformed right precondition even for a left-only name. -/
def buildOn (A B : Model) (edge : Event → Event → Prop) (irr : ∀ e, ¬ edge e e)
    (trans : ∀ {d e f}, edge d e → edge e f → edge d f) : Model :=
  let M := buildSeq A B edge irr trans
  { M with pre := fun e => if e ∈ M.events then seqCondition M A B e else .ff }

end DraftRead
end Silmaril.Semantics.PwT
