module

meta import Silmaril.Semantics.SparcTso.Evaluation.Defs
import Silmaril.Semantics.SparcTso.Quotation.Defs
import Silmaril.Semantics.While.SparcTso.Syntax.Defs
import Silmaril.Semantics.SparcTso.Evaluation.Thms
import Silmaril.Semantics.SparcTso.Buffered.Thms
import Silmaril.Semantics.SparcTso.Fence.Thms
import Silmaril.Semantics.SparcTso.Litmus.Thms

/-! # Constructor, hygiene, evaluation and execution regressions -/

open Silmaril.Semantics Silmaril.Semantics.SparcTso

namespace SparcQuotationTests

open scoped Silmaril.Semantics.While

example (x y : String) :
    (sparc%[x := -2 + y * 3; while ¬ x < 0 ∧ true ∨ false do { y := x }; skip ∥ skip] :
      Cmd String Int) =
    .par (.seq (.assign x (.bin (· + ·) (.val (-2)) (.bin (· * ·) (.var y) (.val 3))))
      (.seq (.whileDo (.conn Bool.or (.conn Bool.and
        (.not (.rel (fun a b => decide (a < b)) (.var x) (.val 0))) (.lit true)) (.lit false))
        (.assign y (.var x))) .skip)) .skip := rfl

example (x : Nat) (v : UInt8) (e : VExp Nat UInt8) (b : BExp Nat UInt8)
    (c : FCmd Nat UInt8) (op : UInt8 → UInt8 → UInt8) (r : UInt8 → UInt8 → Bool) :
    sparcf%[if conn(Bool.xor, ‹b›, rel(r, loc(x + 1), val(v))) then
      { loc(x + 1) := bin(op, ‹e›, x); fence } else { ‹c› }] =
    .ite (.conn Bool.xor b (.rel r (.var (x + 1)) (.val v)))
      (.seq (.assign (x + 1) (.bin op e (.var x))) .fence) c := rfl

#check_failure (sparc%[fence] : Cmd Nat Int)
#check_failure (sparcb%[1 + 2] : BExp Nat Int)

-- Local names shadow macro implementation names. Only caller-supplied terms
-- should resolve to them.
example (Cmd VExp decide x y : Nat) :
    (sparc%[if x = y then { Cmd := VExp } else { decide := x }] :
      Silmaril.Semantics.SparcTso.Cmd Nat Int) =
    .ite (.rel (fun a b => Decidable.decide (a = b)) (.var x) (.var y))
      (.assign Cmd (.var VExp)) (.assign decide (.var x)) := rfl

private def twoReads (x : String) : VExp String UInt8 := sparcv%[x + x]

-- Each read is an independent occurrence. Byte arithmetic wraps.
#guard ((twoReads "x").evalPo ((255, 2) : UInt8 × UInt8)).2 == 1

example (x : String) :
    (Pomset.par (Pomset.single (.read x 255)) (Pomset.single (.read x 2)), 1) ∈
      (twoReads x).ppo := by
  rw [VExp.ppo_eq_range]
  refine ⟨((255, 2) : UInt8 × UInt8), ?_⟩
  exact Prod.ext rfl (show (255 : UInt8) + 2 = 1 by decide)

private def eager (x : String) : BExp String Int := sparcb%[false ∧ (x = -1)]

#guard !((eager "x").evalPo ((eager "x").snapshot fun _ => -1)).2

example (x : String) :
    (eager x).evalPo ((), ((-1 : Int), ())) =
      (Pomset.par (Pomset.single .skip)
        (Pomset.par (Pomset.single (.read x (-1))) (Pomset.single .skip)), false) := rfl

example (x : String) {L : Buf String UInt8} {p : TPomset String UInt8 × Buf String UInt8}
    (h : p ∈ (while%[loc(x) := 1; fence] : FCmd String UInt8).pt L) : p.2 = [] :=
  FCmd.pt_seq_fence_buf _ h

example (x y : String) (hxy : x ≠ y) :
    ∃ P, (P, 3, [(x, 3), (y, 2)]) ∈ (sparcv%[x] : VExp String Int).pt [(x, 3), (y, 2)] :=
  ⟨_, Example33.read_noflush hxy⟩

example (x y : String) (f : String → Nat) :
    (while%[loc(x) := loc(y); loc(y) := loc(x)] : Cmd String UInt8).rename f =
      while%[loc(f x) := loc(f y); loc(f y) := loc(f x)] := rfl

open ExecutionExamples ExecutionExamples.L4

private def quotedDekker : Cmd L4 Nat :=
  while%[(loc(x) := 1; if loc(y) = 0 then { loc(z) := 1 } else { skip }) ∥
         (loc(y) := 1; if loc(x) = 0 then { loc(w) := 1 } else { skip })]

example : quotedDekker = dekker := rfl

example {σ σ' : BState L4 Nat} (hz : σ (.glob .z) = some 0) (hw : σ (.glob .w) = some 0)
    (h : (σ, σ') ∈ quotedDekker.exec) :
    ¬ (σ' (.glob .z) = some 1 ∧ σ' (.glob .w) = some 1) :=
  dekker_program_no_violation hz hw h

-- The two branches in §3.4 inspect the same location.
example (x l r : String) :
    (while%[(loc(x) := 1; if loc(x) = 2 then { loc(l) := 1 } else { skip }) ∥
            (loc(x) := 2; if loc(x) = 1 then { loc(r) := 1 } else { skip })] : Cmd String Int) =
      .par (.seq (.assign x (.val 1))
        (.ite (.rel (fun a b => decide (a = b)) (.var x) (.val 2)) (.assign l (.val 1)) .skip))
        (.seq (.assign x (.val 2))
        (.ite (.rel (fun a b => decide (a = b)) (.var x) (.val 1)) (.assign r (.val 1)) .skip)) :=
  rfl

-- These are the §3.4 pomset claims, independent of program membership.
example : ¬ Executable iriw := iriw_not_executable
example : ¬ Executable peterson₂ := peterson_not_executable

section Migration

-- Legacy quotation still emits constructors, including in match patterns.
private def isSkip : Cmd String UInt8 → Bool
  | sparc%[skip] => true
  | _ => false

example : isSkip (while%[skip]) = true := rfl

-- The new escape leaves existing Lean locations named `atom` usable.
example (atom : String) : (sparc%[atom := atom] : Cmd String UInt8) =
    while%[loc(atom) := loc(atom)] := rfl

-- The same independent reads and eager Boolean operands as above.
example (x : String) : (while%[loc(x) := loc(x) + loc(x)] : Cmd String UInt8) =
    .assign x (twoReads x) := rfl

example (x : String) : (while%[while false ∧ (loc(x) = -1) do { skip }] :
    Cmd String Int) = .whileDo (eager x) .skip := rfl

example (x y : String) :
    (while%[loc(x) := -2 + loc(y) * 3;
      while ¬ loc(x) < 0 ∧ true ∨ false do { loc(y) := loc(x) }; skip ∥ skip] :
      Cmd String Int) =
    sparc%[x := -2 + y * 3; while ¬ x < 0 ∧ true ∨ false do { y := x }; skip ∥ skip] := rfl

-- Function hooks, opaque subtrees and the §3.5 extension preserve FCmd syntax.
private theorem fenced_migration {ι : Type} (x : ι) (v : UInt8)
    (e : VExp ι UInt8) (b : BExp ι UInt8)
    (c : FCmd ι UInt8) (op : UInt8 → UInt8 → UInt8) (r : UInt8 → UInt8 → Bool) :
    (while%[if conn(Bool.xor, ‹b›, rel(r, loc(x), val(v))) then
      { loc(x) := bin(op, ‹e›, loc(x)); fence } else { ‹c› }] : FCmd ι UInt8) =
    sparcf%[if conn(Bool.xor, ‹b›, rel(r, x, val(v))) then
      { x := bin(op, ‹e›, x); fence } else { ‹c› }] := rfl

#check_failure (while%[fence] : Cmd String UInt8)

-- The parallel byte default and direct unfenced SPARC target give the same
-- tree after syntax conversion, including the two occurrences of the read.
private def forked := pwhile%[while x = 0 do { x := x + x ∥ y := 1 }]

private theorem toCmd_quote :
    While.SparcTso.toCmd forked =
      (while%[while x = 0 do { x := x + x ∥ y := 1 }] : Cmd String UInt8) := rfl

end Migration

end SparcQuotationTests
