module

import Silmaril.Semantics.While.SparcTso.Syntax.Thms
import Silmaril.Semantics.SparcTso.Quotation.Defs

/-! # Quoted byte commands and an aliasing renaming -/

open Silmaril.Semantics Silmaril.Semantics.While.SparcTso
open scoped Silmaril.Semantics.SparcTso

example (x y : String) :
    fromCmd (sparc%[while ¬ x = 0 do { x := x + 1 ∥ y := x }] : SparcTso.Cmd String UInt8) =
      .whileDo (.not (.rel (fun a b => decide (a = b)) (.var x) (.val 0)))
        (.par (.atom (.assign x (.bin (· + ·) (.var x) (.val 1)))) (.atom (.assign y (.var x)))) :=
  rfl

private def put (x : Bool) : While.Program Bool UInt8 Empty :=
  .atom (.assign x (.val 7))

-- Syntax conversion reflects equality. A noninjective location map need not.
example : seqToCmd (put true) ≠ seqToCmd (put false) ∧
    (seqToCmd (put true)).rename (fun _ => ()) =
      (seqToCmd (put false)).rename (fun _ => ()) := by
  refine ⟨fun h => ?_, rfl⟩
  cases seqToCmd_injective h
