module

import Silmaril.SSA.IndexedParallel.Lower.Thms

/-! # A lower-tier observation can distinguish both branch order and bracketing. -/

namespace Silmaril.SSA.IndexedParallel.Lower.Regression

open CategoryTheory Silmaril.Isotope Semantics
open Parallel (Tier CaseTypes Control)
open Parallel.Institution (Model)
open Silmaril.Isotope.Institution (InstrSig)
open IndexedProducts (Profile Spelling)

abbrev Code := Ty Unit
abbrev number : Code := .base ()
abbrev D := Ty.denote (fun _ : Unit => Nat)
abbrev Γ : Ctx Empty Code := .nil
abbrev sig : InstrSig Code Bool := @InstrSig.mk _ _ Nat ⟨fun _ => .unit, fun _ => number⟩ ⟨fun _ => true⟩

/-- Log zero on entry to a fork, and the instruction number on each read.
The operation runs left before right and has observable grouping. -/
def logModel : Model D sig where
  M := StateM (List Nat)
  par a b := do
    modify (· ++ [0])
    return (← a, ← b)
  instr := @InstructionModel.mk _ _ _ _ sig.hasTy fun i _ => do
    modify (· ++ [i])
    return i

def γ : FreeEnv D Γ := fun x => x.elim
def ρ : BoundEnv D .nil := fun i => i.elim0

variable {t : Tier} [CaseTypes t Code] {p : Profile} {n : Nat} {β : BoundCtx Code n}

def read (i : Nat) : Term t p sig Γ β number := .op (P := sig) i .unit

abbrev mix {k : Nat} : Spelling .mixed k := .indexed (.inr rfl)
abbrev types : Fin 3 → Code := Fin.cons number (Fin.cons unit (fun _ => number))

def args : (i : Fin 3) → Term t .mixed sig Γ β (types i) :=
  Fin.cons (read 1) (Fin.cons .unit (fun _ => read 2))

def first : Term .seq .mixed sig Γ .nil number :=
  .bindPar mix types args (.slot .nil types 0)

def seqRun (a : Term .seq p sig Γ .nil number) : Nat × List Nat :=
  (a.expand.eval (by decide) (Control.seq D Id) logModel γ ρ).run []

theorem first_log : seqRun first = (1, [0, 1, 0, 2]) := rfl

/-- An empty binder does not fork. An empty tuple *eliminator* must still run its operand. -/
example : seqRun (.bindPar mix Fin.elim0 (fun i => i.elim0) (read 4)) = (4, [4]) := rfl
example : seqRun (.letTuple mix Fin.elim0 (.let₁ (read 5) .unit) (read 4)) = (4, [5, 4]) := rfl

example : seqRun (.par .unary (fun _ => number) (fun _ => read 3)) = (3, [3]) := rfl
example : seqRun (.get mix types 0 (.tuple mix types args)) = (1, [1, 2]) := rfl

def leftGrouped : Term .seq .mixed sig Γ .nil number :=
  .let₂ (.par₂ (.par₂ (read 1) .unit) (read 2)) (.let₂ (.bv 1) (.bv 1))

theorem left_log : seqRun leftGrouped = (1, [0, 0, 1, 2]) := rfl

/-- Both programs observe the same field. Only the grouping changed. -/
theorem regrouping_fails :
    ¬ ((letParInstitution Γ D .mixed).obj sig).Sat logModel (first.equate (by decide) leftGrouped) := by
  intro h
  have he : seqRun first = seqRun leftGrouped := congrArg (fun m => StateT.run m []) (h γ ρ)
  rw [first_log, left_log] at he
  cases he

def swapped (b : Bool) : Term .seq .binary sig Γ .nil number :=
  if b then .let₂ (.par₂ (read 2) (read 1)) (.bv 0)
  else .let₂ (.par₂ (read 1) (read 2)) (.bv 1)

theorem permutation_fails : seqRun (swapped true) ≠ seqRun (swapped false) := by
  change @Ne (Nat × List Nat) (1, [0, 2, 1]) (1, [0, 1, 2])
  decide

/-- Non-injective opcode morphisms are allowed. -/
def merge : sig ⟶ sig := ⟨fun _ => 7, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

example : seqRun (first.map merge) = (7, [0, 7, 0, 7]) := rfl

example : ((letParInstitution Γ D .binary).obj sig).Sat (logModel.reduct merge)
    ((swapped true).equate (by decide) (swapped false)) := by
  intro _ _
  rfl

/-- The third arm has the same payload type as the first. Only that arm runs,
and moving under the right-sum temporary preserves the ambient slot. -/
abbrev locals : BoundCtx Code 1 := .snoc .nil number
def arms : (i : Fin 3) → Term .case .mixed sig Γ (.snoc locals (types i)) (product number number) :=
  Fin.cons (.pair (read 4) (.bv 0))
    (Fin.cons (.pair (read 5) (read 6)) (fun _ => .pair (.bv 1) (.bv 0)))

def selected : Term .case .mixed sig Γ .nil (product number number) :=
  .let₁ (read 3) (.switch LetParCase.hasCase mix types
    (.tag LetParCase.hasCase mix types 2 (.get mix types 2 (.par mix types args))) arms)

theorem selected_log :
    (selected.expand.eval (by decide) (Control.case D Id) logModel γ ρ).run [] =
      (((3 : Nat), (2 : Nat)), [3, 0, 1, 0, 2]) := rfl

example (z : Term .case .indexed sig Γ .nil empty) :
    (Term.switch LetParCase.hasCase Profile.indexed.nil Fin.elim0 z (fun i => i.elim0)
      (B := number)).expand = z.expand.abort (h := LetParCase.hasCase) := rfl

namespace Interfaces

open Profiles (Interface Sign equivalence)

universe u v

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] (D : τ → Type v)
  [ProductModel D] [UnitModel D] (Δ : Ctx Empty τ) (p q : Profile)

/-- This signature comparison typechecks without even a type former for sums. -/
example :
    let E := equivalence .seq p τ ε
    let F := equivalence .seq q τ ε
    E.functor ⋙ letParInstitution Δ D p ≅
      (E.trans F.symm).functor ⋙ (F.functor ⋙ letParInstitution Δ D q) :=
  Profiles.between (by decide) (Control.seq D Id) Δ p _ q _

def output : Interface .case .mixed Code :=
  .sum LetParCase.hasCase (.binary (by decide))
    (Fin.cons (.native number) (fun _ => .prod mix (fun _ : Fin 0 => .native number)))

def raw : Sign .case .mixed Code Bool :=
  @InstrSig.mk _ _ Unit
    ⟨fun _ => .prod mix (fun i => .native (types i)), fun _ => output⟩ ⟨fun _ => true⟩

abbrev E := equivalence .case .mixed Code Bool

example : (E.functor.obj raw).hasTy.src () = product number (product unit number) := rfl
example : (E.functor.obj raw).hasTy.trg () = coprod number unit := rfl
example : (E.functor.obj raw).hasEff.eff () = true := rfl
example : raw ≅ E.inverse.obj (E.functor.obj raw) := E.unitIso.app raw

end Interfaces
end Silmaril.SSA.IndexedParallel.Lower.Regression
