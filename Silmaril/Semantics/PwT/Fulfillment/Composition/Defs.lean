module

public import Silmaril.Semantics.PwT.Fulfillment.Defs
public import Silmaril.Semantics.PwT.Sequence.Defs

/-! # Exact reads-from restriction in PAR, SEQ and IF

The Leaky Semicolon, artifact draft, Fig. 1 and Def. 5.1 (P7/S7/I7).
These clauses concern pairs of names, including names shared by operands.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT.Fulfillment

/-- The operand square Eᵢ × Eᵢ. -/
def Inside (A : Model) (d e : Event) : Prop := d ∈ A.events ∧ e ∈ A.events

def restrict (A : Model) (rf : RF) : RF := fun d e => Inside A d e ∧ rf d e

/-- Fig. 1. Equality with the restriction also entails inclusion in the
parent relation and support of the operand relation. -/
def Respects (rf : RF) (A : Model) (ra : RF) : Prop :=
  ∀ d e, ra d e ↔ restrict A rf d e

/-- The identical RF clause in P7, S7 and I7. -/
def RespectsBoth (rf : RF) (A B : Model) (ra rb : RF) : Prop :=
  Respects rf A ra ∧ Respects rf B rb

/-- No read in A draws from outside A. -/
def SourceClosed (A : Model) (rf : RF) : Prop :=
  ∀ {d e}, rf d e → e ∈ A.events → d ∈ A.events

/-- M7b for blockers newly encountered when embedding A in P.
For endpoints in A, equality with such a blocker is impossible. -/
def OutsideSeparated (P A : Model) (d e : Event) : Prop :=
  ∀ c ∈ P.events, c ∉ A.events → (P.label c).blocks (P.label e) = true →
    P.dep c d ∨ P.dep e c

def AgreeOnOverlap (A B : Model) (ra rb : RF) : Prop :=
  ∀ d e, Inside A d e → Inside B d e → (ra d e ↔ rb d e)

/-- Exactly the pairs on the union outside both operand squares. -/
def Cross (A B : Model) (d e : Event) : Prop :=
  (d ∈ A.events ∧ d ∉ B.events ∧ e ∈ B.events ∧ e ∉ A.events) ∨
  (d ∈ B.events ∧ d ∉ A.events ∧ e ∈ A.events ∧ e ∉ B.events)

/-- Keep the prescribed edges. Consult the extra relation only on cross pairs. -/
def glue (A B : Model) (ra rb extra : RF) : RF :=
  fun d e => ra d e ∨ rb d e ∨ (Cross A B d e ∧ extra d e)

/-- Conditions on the two prescribed relations for an MCA1 extension
on the fixed union. Neither operand is required to cover its reads. -/
structure Compatible (P A B : Model) (ra rb : RF) : Prop where
  left : M7 A ra
  right : M7 B rb
  agree : AgreeOnOverlap A B ra rb
  outsideLeft : ∀ {d e}, ra d e → OutsideSeparated P A d e
  outsideRight : ∀ {d e}, rb d e → OutsideSeparated P B d e

end Silmaril.Semantics.PwT.Fulfillment
