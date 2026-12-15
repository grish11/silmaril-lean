module

import Silmaril.Logic.WhileInstitution.Signatures.Thms

/-! # Two nonidentity signature changes for byte programs -/

namespace Silmaril.Proofs.Logic.WhileInstitution.Signatures.Examples

open CategoryTheory Silmaril.Semantics.While Silmaril.Logic.WhileInstitution
open Silmaril.Logic.WhileInstitution.Signatures
open Silmaril.Logic.Institution.Observational (Sentence)

namespace Fixed

/-- Each operation symbol takes one byte. A signature map changes only the symbol. -/
def byteOps : Type ⥤ Type where
  obj K := K × UInt8
  map f := ↾(fun p => (f p.1, p.2))
  map_id _ := rfl
  map_comp _ _ := rfl

inductive Output where
  | log
  | send

def route : Unit ⟶ Output := ↾(fun _ => Output.send)

abbrev P := programs (fixed Type String) UInt8 byteOps

def write (K : Type) (op : K) : Program String UInt8 (K × UInt8) :=
  .seq (.atom (.assign "x" (.val 7))) (.atom (.extra (op, 7)))

theorem route_write : P.map route (write Unit ()) = write Output .send := rfl

/-- Equation transport for any target observation assignment. -/
theorem equation (N : Model P UInt8 Output) :
    Sentence.Holds N (.eq (write Output .send) .skip) ↔
      Sentence.Holds ((plain P UInt8).reduct route N) (.eq (write Unit ()) .skip) :=
  (plain P UInt8).sat_map route N (.eq (write Unit ()) .skip)

/-- Forgetting the output symbol merges two distinct extension commands. -/
def forget : Output ⟶ Unit := ↾(fun _ => ())

theorem forget_not_injective : ¬ Function.Injective (P.map forget) := by
  intro h
  have ops := ((programs_map_injective_iff (fixed Type String) UInt8 byteOps forget).1 h).2
  have eq : (Output.log, (7 : UInt8)) = (Output.send, 7) := ops rfl
  cases eq

end Fixed

namespace Varying

abbrev I := 𝟭 Type

/-- An extension carries a byte expression whose free names must also move. -/
abbrev P := parallelPrograms I UInt8 (values I UInt8)

def rename (swap : Bool) : Bool ⟶ String :=
  ↾(fun b => if b == swap then "x" else "y")

theorem rename_injective (swap : Bool) : Function.Injective (rename swap) := by
  intro a b h
  cases swap <;> cases a <;> cases b <;> first | rfl | contradiction

theorem program_injective (swap : Bool) : Function.Injective (P.map (rename swap)) :=
  (parallelPrograms_map_injective_iff I UInt8 (values I UInt8) (rename swap)).2
    ⟨rename_injective swap, VExpr.map_injective (rename_injective swap)⟩

def fork {ι : Type} (dst src : ι) : PProgram ι UInt8 (VExpr ι UInt8) :=
  .par (.ite (.rel (· == ·) (.var src) (.val 0))
    (.atom (.assign dst (.bin (· + ·) (.var src) (.val 1)))) .skip)
    (.atom (.extra (.var dst)))

theorem rename_fork : P.map (rename false) (fork false true) = fork "x" "y" := rfl
theorem swap_fork : P.map (rename true) (fork false true) = fork "y" "x" := rfl

/-- A syntax test. Look for an assignment to "x" in the left then branch. -/
def observe : Model P UInt8 String
  | .par (.ite _ (.atom (.assign dst _)) _) _ => {b | dst = "x" ∧ b = 7}
  | _ => ∅

def claim : Sentence (P.obj Bool) := .le (fork false true) .skip

theorem refinement (swap : Bool) :
    Sentence.Holds observe (claim.map (P.map (rename swap))) ↔
      Sentence.Holds ((plain P UInt8).reduct (rename swap) observe) claim :=
  (plain P UInt8).sat_map (rename swap) observe claim

theorem fails_at_x : ¬ Sentence.Holds ((plain P UInt8).reduct (rename false) observe) claim :=
  fun h => h (a := (7 : UInt8)) ⟨rfl, rfl⟩

theorem holds_at_y : Sentence.Holds ((plain P UInt8).reduct (rename true) observe) claim := by
  intro b hb
  exact (show "y" ≠ "x" by decide) hb.1

end Varying
end Silmaril.Proofs.Logic.WhileInstitution.Signatures.Examples
