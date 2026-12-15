module

public import Silmaril.Semantics.PwT.Denotation.Defs

/-!
# Guarded alternatives of a relaxed register copy

A witness exposes the operands and guards of the fixed-location Coq
derivation. It adds no new semantic rule or field to the pomset.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

/-- Canonical Coq read candidate with the weakest R3 preconditions. The
constructor uses fallback r. The READ proof must justify every fallback. -/
noncomputable def readAlternatives (es : List Event) (α : ThreadId) (r : Reg)
    (μ : Mode) (x : Loc) (v : Event → Value) (g : Event → Formula) : Model := by
  classical
  exact Model.ofNamed es (fun d => ⟨.load false μ x (v d), α⟩) (fun _ _ => False)
    (fun _ h => h) (fun h _ => h) (fun d => if d ∈ es then .q x else .tt)
    (fun D => readPT es r x v g D r) .tt

/-- The witnesses in a derivation of `x := i ; (r := x ; y := r)`. -/
structure CopyWitness (α : ThreadId) (r : Reg) (x y : Loc) (i : Value) (P : Model) where
  init : Model
  load : Model
  store : Model
  pair : Model
  initial : Event → Value
  loaded : Event → Value
  stored : Event → Value
  guard : Event → Formula
  writeInit : Write init α x (.val i) .relaxed initial
  read : Read load α r .relaxed x loaded guard
  write : Write store α y (.reg r) .relaxed stored
  inner : Seq pair load store
  outer : Seq P init pair

/-- W4 at a complete literal initializer, before the read is applied. -/
def afterInit (w : World) (x : Loc) (i : Value) : World := (w.setQ x true).setLoc x i

/-- Some initialized valuation selects this listed read name. -/
def CopyWitness.Selectable {α : ThreadId} {r : Reg} {x y : Loc} {i : Value} {P : Model}
    (c : CopyWitness α r x y i P) (d : Event) : Prop :=
  d ∈ c.load.events ∧ ∃ w, (c.guard d).Holds (afterInit w x i)

end Silmaril.Semantics.PwT
