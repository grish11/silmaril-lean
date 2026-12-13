module

public import Silmaril.Semantics.PwT.DraftSequence.Defs

/-!
# Rebracketing named draft results

The Leaky Semicolon, artifact evaluation draft at
`weakmemory/pwt` revision `db71212434a3d661a882c150458b4337ed68589e`.
The main judgment is on the carrier of Fig. 1 and §4.7. SeqTotal
records the additional equation off the carrier.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

namespace DraftRead

/-- For a supported read, each operand sees its full support within
this index. Other names use the ambient strict predecessors. -/
def eventIndex (P : Model) (e : Event) : EventSet :=
  if (P.label e).isRead then P.support else fun d => P.dep d e

/-- The extra left-bracketing disjunct at a name exclusive to A
must imply the right-bracketing precondition. All valuations in
the value domain count, including those inconsistent with labels. -/
def Absorbs (a : DraftRead) (P A B C : Model) : Prop :=
  ∀ e ∈ A.events, e ∉ B.events → e ∉ C.events →
    ∀ w, a.InDomain w →
      (A.transform (eventIndex P e) (B.transform (eventIndex P e) .ff)).Holds w →
        (A.pre e).Holds w ∨ (A.transform (eventIndex P e) .ff).Holds w

/-- Stronger interpretation of S3 with the library default label
outside the carrier. This records the extra equation explicitly. -/
def SeqTotal (a : DraftRead) (P A B : Model) : Prop :=
  a.SeqOn P A B ∧ ∀ e, a.EquivOn (P.pre e) (seqCondition P A B e)

end DraftRead
end Silmaril.Semantics.PwT
