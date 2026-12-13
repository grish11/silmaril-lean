module

public import Silmaril.Semantics.PwT.DraftSequence.Defs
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

/-- Def. 9.4 WRITE with a single name, guard tt and matching literal. -/
def initWrite (a : DraftRead) (α : ThreadId) (h : Event) (i : Value) : Model :=
  withOutside (literalWrites [h] α a.x i) .ff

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
