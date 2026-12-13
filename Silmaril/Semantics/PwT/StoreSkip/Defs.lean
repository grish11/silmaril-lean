module

public import Silmaril.Semantics.PwT.ConditionalCopy.Defs
public import Silmaril.Semantics.PwT.Copy.Defs

/-! # An initialized read followed by a literal store or skip (§4.6) -/

@[expose] public section

namespace Silmaril.Semantics.PwT

def storeSkip (r : Reg) (x y : Loc) (i k : Value) : Stmt :=
  .seq (.write x .relaxed (.val i)) (.seq (.read r x .relaxed)
    (.ite (.reg r) (.write y .relaxed (.val k)) .skip))

/-- Both arms have denotations even when the WRITE has empty support.
The formula parameter also admits guards outside Coq statement syntax. -/
structure StoreSkip (α : ThreadId) (r : Reg) (x y : Loc) (i k : Value)
    (g : Formula) (P : Model) where
  init : Model
  load : Model
  store : Model
  skip : Model
  suffix : Model
  pair : Model
  initial : Event → Value
  loaded : Event → Value
  stored : Event → Value
  guard : Event → Formula
  writeInit : Write init α x (.val i) .relaxed initial
  read : Read load α r .relaxed x loaded guard
  write : Write store α y (.val k) .relaxed stored
  empty : Skip skip
  branch : Branch suffix store skip g
  inner : Seq pair load suffix
  outer : Seq P init pair

def StoreSkip.Selectable {α : ThreadId} {r : Reg} {x y : Loc} {i k : Value} {g : Formula} {P : Model}
    (h : StoreSkip α r x y i k g P) (d : Event) : Prop :=
  d ∈ h.load.events ∧ ∃ w, (h.guard d).Holds (afterInit w x i)

/-- One observed read name. Specify the write and edge, or exclude
*every* relaxed destination write by this thread, regardless of value. -/
def Copy.StoreOutcome (c : Copy) (P : Model) (d : Event) : Option Bool → Prop
  | some b => ∃ e, c.Observes P d e ∧ (P.dep d e ↔ b = true)
  | none => d ∈ P.events ∧ P.label d = c.readLabel ∧
      (∀ f ∈ P.events, (P.label f).isRead → f = d) ∧
      ∀ e ∈ P.events, ∀ v, P.label e ≠ ⟨.store .plain .relaxed c.dst v, c.thread⟩

end Silmaril.Semantics.PwT
