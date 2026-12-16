module

public import Silmaril.SSA.AssertionSigma.Heap.Thms
public import Silmaril.SSA.AssertionSigma.Settings.Thms

/-!
# Effective assertions on finite heaps

Neel Krishnaswami, *SSA v2*, `notes/lab-sigma.md` §§3.2, 5.
We give the existing powerset heap with two addresses an effective coding.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.TwoCells

open AssertionPowerset
open Nat.Partrec (Code)

/-- Code a partial heap on two addresses by the presence and contents of each cell. -/
def slots (V : Type) : Heap Bool V ≃ Option V × Option V where
  toFun h := (h.get false, h.get true)
  invFun s := ⟨fun b => cond b s.2 s.1, Set.toFinite _⟩
  left_inv _ := Heap.ext (by intro b; cases b <;> rfl)
  right_inv _ := rfl

scoped instance coding {V : Type} [Primcodable V] : Primcodable (Heap Bool V) :=
  Primcodable.ofEquiv _ (slots V)

/-- One address holds a program. The second address is initially free. -/
def initial (c : Code) : Heap Bool Code := (slots Code).symm (some c, none)

/-- The second address supplies a time bound. Empty cells have fixed defaults. -/
def bounded : Set (Heap Bool Code) := {h |
  Code.evaln (Encodable.encode ((h.get true).getD .zero)) ((h.get false).getD .zero) 0 = none}

end Silmaril.SSA.AssertionSigma.TwoCells
