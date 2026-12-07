module

public import Silmaril.Computability.Pds.PackSolver.Defs
public import Silmaril.Computability.Pds.Preflight.Defs
public import Silmaril.Computability.Pds.RawClass.Defs

/-!
# The raw PDS solver, one program

`rawProgram` is [the joined machine](../PackSolver/Defs.lean) with
[the preflight](../Preflight/Defs.lean) as its front: the semantic validator, then the packer,
then — retargeted at the packer's `hand` only — the prepared query machine on the shared frame,
and the answer read. `rawSolver` packages
it as a `UniformHaltingClock.Program` whose input alphabet is `Bool`, with the identity input
coding and the answer read off the first state component.

`rawClock` is the exponential clock the theorems charge it against: `2 ^ (1024 * (|bs| + 1))`.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.RawSolver

open Silmaril.Computability
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Pack
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.PackSolver
open Silmaril.Computability.Pds.Preflight
open Silmaril.Computability.UniformHaltingClock
open Turing

/-- The front: the validator, then the packer. -/
abbrev FLbl := QLbl ⊕ PLbl

/-- **The raw solver's program**: the preflight, whose packer's handoff jumps to `wProgram`. -/
def rawProgram : OLbl FLbl → TM2.Stmt oalph (OLbl FLbl) OSt :=
  solveProgram (preProgram packDown) (.inr .hand)

/-- Every stack alphabet is finite. -/
@[instance_reducible] def oalphFinite : ∀ k, Fintype (oalph k)
  | .inl (.inl .inp) => inferInstanceAs (Fintype Bool)
  | .inl (.inl .out) => inferInstanceAs (Fintype Bool)
  | .inl (.inl (.ctr _)) => inferInstanceAs (Fintype Unit)
  | .inl (.inr _) => inferInstanceAs (Fintype WSym)
  | .inr _ => inferInstanceAs (Fintype WSym)

/-- **The raw solver as a finite TM2**, started on the raw bits. -/
def rawTM : FinTM2 where
  K := OStk
  k₀ := .inl (.inl .inp)
  k₁ := .inl (.inl .out)
  Γ := oalph
  Λ := OLbl FLbl
  main := .inl (.inl (.lst .states .l1))
  σ := OSt
  initialState := (.start, wStart)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := rawProgram

/-- **The raw solver as a `Program`**: identity input coding, the answer read off the state. -/
def rawSolver : Program where
  tm := rawTM
  finiteAlphabet := oalphFinite
  inputSymbol := Equiv.refl Bool
  answer := answerOf

/-- **The prepared query machine's run on a query's frame**: within the single exponential in
the frame, halting with an answer token that is the queried configuration's reachability.
#7944 proves it for valid queries with duplicate-free declarations (`run_of_nodup`). -/
def FrameRun (q : Encode.Query) : Prop :=
  ∃ (j : Nat) (w' : WSt) (b : Bool),
    j ≤ 2 ^ (129 * ((queryFrame q.states q.system q.automaton q.letters q.queryState q.stack
      []).length + 1)) ∧
    Stage.RunsTo wProgram j
      (wcfg .fg0 wStart (wska [] [] [] [] (queryFrame q.states q.system q.automaton q.letters
        q.queryState q.stack []) [] [] [] [] []))
      (whlt w' (wska [bitSym b] [] (stateStore q.automaton.final) [] [] [] [] [] [] [])) ∧
    (b = true ↔ q.system.Reaches (Saturation.configSet q.automaton) (Checker.queryConfig q))

/-- **Open:** `FrameRun` for **every** valid query, repeated declarations included. This is the
one obligation between the theorems here and `RawClass.Task.rawSolver`
(`rawSolver_of_frameRuns`). -/
def Task.frameRuns : Prop := ∀ q : Encode.Query, Checker.valid q = true → FrameRun q

/-- The clock: `2 ^ (1024 * (|bs| + 1))`. -/
def rawClock : PolynomialClock := ⟨1024, by decide, 1⟩

end Silmaril.Computability.Pds.RawSolver

end
