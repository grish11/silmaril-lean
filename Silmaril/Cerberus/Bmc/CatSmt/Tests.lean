module

import Silmaril.Cerberus.Bmc.Cat.RC11.Defs
import Silmaril.Cerberus.Bmc.CatSmt.Thms

namespace Silmaril.Cerberus.Bmc.CatSmt.Tests

open Cat Silmaril.Logic.Smt

private def decls : List (String × Ty) := [("back.rf", .bool)]

private def eventSet (s : BaseSet) (i : Fin 2) : Bool :=
  (s == .r && i == 0) || (s == .w && i == 1)

private def edges (rf : Bool) (r : BaseRel) (a b : Fin 2) : Bool :=
  (r == .po && a == 0 && b == 1) || (r == .rf && a == 1 && b == 0 && rf)

private def candidate (rf : Bool) : Env 2 where
  active _ := true
  visible _ := true
  set := eventSet
  rel := edges rf

-- Read 0 precedes write 1. The single symbolic cell can add write-to-read RF
-- in the opposite direction, closing the cycle forbidden by RC11's sb_rf check.
private def inputs : Inputs 2 where
  active _ := .bool true
  set s i := .bool (eventSet s i)
  rel r a b := if (r == .rf && a == 1 && b == 0) then .var "back.rf" else .bool (edges false r a b)

private def terms : List Term := (compileChecks RC11.program inputs).toOption.getD []
private def fixture : Script := script decls terms

private theorem compiled : compileChecks RC11.program inputs = .ok terms := by rfl

example : compileScript RC11.program inputs decls = .ok fixture := by rfl

-- Resolving an ordinary binding's own name fails before evaluating its body.
example : compileChecks { RC11.program with bindings := [
      ⟨.ordinary "loop", .plus (.ref (.ordinary "loop"))⟩] } inputs =
    .error (.unknownName (.ordinary "loop")) := by rfl

private theorem interprets (ρ : Model) (rf : Bool) (h : ρ "back.rf" = .bool rf) :
    Interprets decls ρ inputs (candidate rf) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro r a b
  change (if (r == .rf && a == 1 && b == 0) then Term.var "back.rf" else
    .bool (edges false r a b)).eval decls ρ = some (.bool (edges rf r a b))
  by_cases hr : (r == .rf && a == 1 && b == 0) = true
  · have hpo : (r == .po) = false := by cases r <;> simp_all
    simp [edges, hr, hpo, Term.eval, decls, h]
  · simp [edges, hr, Term.eval]

private theorem pass : RC11.program.evalChecks (candidate false) =
    .ok [true, true, true, true, true] := by rfl

-- These results are in the pinned source constraint order: coh, atomic1,
-- atomic2, sc, sb_rf. In particular sb_rf fails without a syntactic false assertion.
private theorem reject : RC11.program.evalChecks (candidate true) =
    .ok [false, true, true, true, false] := by rfl

example : fixture.Sat := by
  let ρ : Model := fun _ => .bool false
  exact ⟨ρ, (script_holds_iff (interprets ρ false rfl) compiled).mpr
    ⟨rfl, _, pass, rfl⟩⟩

example {ρ : Model} (hr : ρ "back.rf" = .bool true) : ¬ fixture.Holds ρ := by
  intro h
  obtain ⟨_, bs, hb, hall⟩ := (script_holds_iff (interprets ρ true hr) compiled).mp h
  rw [reject] at hb
  cases hb
  contradiction

end Silmaril.Cerberus.Bmc.CatSmt.Tests
