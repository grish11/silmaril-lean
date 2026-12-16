module

import Silmaril.SSA.UnconditionalConsequence.Thms

/-! # Clients of premise-free separation on Set -/

open SSA.CalculiTranslations.Factorial
open Silmaril.SSA.CalculusInstitution Silmaril.SSA.SameBaseConsequence
open Silmaril.SSA.UnconditionalConsequence Rescan Countdown

example : rewrite.source = signature := rfl
example : rewrite.link = SigMap.identity signature := rfl
example : rewrite.equation.judgment = ([number], .unit) := rfl
example : IsEmpty signature.EOp := inferInstanceAs (IsEmpty Empty)

example : (((Freyd.iter .imp).monadicIsos Type).room signature).Entails ∅ rewrite ∧
    ¬ (((Freyd.iter.{0,0,1} .imp).categoricalIsos Type).room signature).Entails ∅ rewrite :=
  separation

-- Agreement at *every* singleton of the countermodel.
example (n : ℕ) :
    Scan.point model ((.unit, ⟨n⟩) : Input.{0}) (interpretation.interp slow) =
      Scan.point model (.unit, ⟨n⟩) (interpretation.interp fast) :=
  pointwise interpretation _

example : slowCost.{0} (.unit, ⟨0⟩) .unit 0 := (slow_iff _ _).mpr rfl

example : slowCost.{0} (.unit, ⟨9⟩) .unit 99 ∧ fastCost.{0} (.unit, ⟨9⟩) .unit 9 :=
  ⟨(slow_iff _ _).mpr rfl, (fast_iff _ _).mpr rfl⟩

-- All pure instructions, including the test, may be arbitrary.
example {K : SSA.IndexedElgotFreyd.{0} Type} (I : SSA.Interp signature K)
    [Finite (I.ty number)] : I.interp slow = I.interp fast :=
  (sat_iff I).mp (of_finite I)

-- The same categorical interpretation still refutes the checked flat equation.
example : ¬ ((Freyd.program.{0,0,1}.categoricalIsos Type).room signature).Sat
    witness (rewrite.translate toProgram.equation) :=
  fun h => witness_fails ((sat_program witness rewrite).mp h)
