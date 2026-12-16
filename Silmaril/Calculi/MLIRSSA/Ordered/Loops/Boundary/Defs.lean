module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Control.Thms

/-! # A blocked primitive and a productive loop with the same finite outcomes -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Boundary

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)

inductive Op : Dialect Empty PUnit where
  | restart (enabled : Bool) : Op [] [.control 2]

def model : Loops.Model Op where
  value := Empty.elim
  State := Unit
  Fault := Empty
  step
    | .restart false, _, _ => ∅
    | .restart true, _, _ => {Sum.inr (.cons ⟨1⟩ .nil, ())}

def body (enabled : Bool) : Code Op [[]] [.control 2] :=
  .prim (.restart enabled) .nil (.yield (.cons (.output (1 : Fin 2) .head) .nil))

def code (enabled : Bool) : Code Op [] [] :=
  .feedback .nil (body enabled) (.yield .nil)

def initial : Carry model [] := (.nil, ())

end Silmaril.MLIRSSA.Ordered.Loops.Boundary
