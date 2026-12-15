module

public import Silmaril.Semantics.PwT.SelectedCopy.Defs

/-!
# Control dependencies of an initialized conditional copy

The two writes may share names. The guard parameter separates Coq's
nonzero expression test from the formula in the §4.6 example.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

/-- Keep the named order and labels of P and install I3–I5. -/
def buildBranch (P A B : Model) (g : Formula) : Model :=
  { P with
    pre := ifPre A B g
    transform := fun D => choose g (A.transform D) (B.transform D)
    termination := (g.conj A.termination).disj (g.neg.conj B.termination) }

def conditionalCopy (r : Reg) (x y : Loc) (i k : Value) : Stmt :=
  .seq (.write x .relaxed (.val i)) (.seq (.read r x .relaxed)
    (.ite (.reg r) (.write y .relaxed (.reg r)) (.write y .relaxed (.val k))))

/-- All relational witnesses. Only the nonzero specialization corresponds
to the register conditional in `conditionalCopy`. -/
structure ConditionalCopy (α : ThreadId) (r : Reg) (x y : Loc) (i k : Value)
    (g : Formula) (P : Model) where
  init : Model
  load : Model
  yes : Model
  no : Model
  stores : Model
  pair : Model
  initial : Event → Value
  loaded : Event → Value
  copied : Event → Value
  literal : Event → Value
  guard : Event → Formula
  writeInit : Write init α x (.val i) .relaxed initial
  read : Read load α r .relaxed x loaded guard
  copy : Write yes α y (.reg r) .relaxed copied
  constant : Write no α y (.val k) .relaxed literal
  branch : Branch stores yes no g
  inner : Seq pair load stores
  outer : Seq P init pair

variable {α : ThreadId} {r : Reg} {x y : Loc} {i k : Value} {g : Formula} {P : Model}

def ConditionalCopy.Selectable (c : ConditionalCopy α r x y i k g P) (d : Event) : Prop :=
  d ∈ c.load.events ∧ ∃ w, (c.guard d).Holds (afterInit w x i)

/-- The arm taken at z contains this very name and its value agrees.
I2 already requires identical labels on overlap. -/
def ConditionalCopy.Matches (c : ConditionalCopy α r x y i k g P)
    (test : Value → Prop) (e : Event) (z : Value) : Prop :=
  (test z ∧ e ∈ c.yes.events ∧ z = c.copied e) ∨
  (¬ test z ∧ e ∈ c.no.events ∧ k = c.literal e)

end Silmaril.Semantics.PwT
