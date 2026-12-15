module

public import Silmaril.Semantics.PwT.Denotation.Defs

/-! # Sequential witnesses for the Coq PwT semantics

Adapted from SeqBuilder.v (MIT, see `NOTICES/PwT`). An ambient model can
supply the strict order. The builder restricts it to the two supports.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

/-- Inclusion by event name, with the same labels and induced order.
There is no down-closure requirement and no condition on logical fields. -/
structure Projects (P A : Model) : Prop where
  sub : ∀ e ∈ A.events, e ∈ P.events
  label : ∀ e ∈ A.events, P.label e = A.label e
  order : ∀ d ∈ A.events, ∀ e ∈ A.events, P.dep d e ↔ A.dep d e

def seqLabel (A B : Model) (e : Event) : Action :=
  if e ∈ A.events then A.label e else B.label e

/-- A builder for any supplied strict order. The resulting order is
restricted to the union. Well-formedness and both projections are separate
obligations of the relational rule. -/
def buildSeq (A B : Model) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {a b c}, edge a b → edge b c → edge a c) : Model :=
  let Q := Model.ofNamed (A.events ++ B.events) (seqLabel A B) edge irr trans
    (fun _ => .tt) (seqFamily A.transform B.transform)
    (seqTerm A.support A.transform A.termination B.termination)
  { Q with pre := seqPre A.events B.events Q.label Q.dep A.pre B.pre A.transform }

end Silmaril.Semantics.PwT
