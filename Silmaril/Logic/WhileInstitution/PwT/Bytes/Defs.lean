module

public import Mathlib.CategoryTheory.Functor.Const
public import Silmaril.Logic.WhileInstitution.Programs.Defs
public import Silmaril.Logic.WhileInstitution.PwT.Comparison
public import Silmaril.Logic.PwTInstitution.Sparc.Defs
public import Silmaril.Semantics.While.Expressions.Defs

/-! # Shared WHILE assignments to PwT memory -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.PwT

open Silmaril.Semantics.PwT (Loc Reg ThreadId)
open Silmaril.Semantics.PwT.Frontend (Shared)
open CategoryTheory
open Silmaril.Semantics.While (Atom BExpr PProgram)
open PwTInstitution (concrete)

/-- Variables here address shared memory. The syntax has byte literals and no extra leaves. -/
abbrev ByteProgram := PProgram Loc UInt8 Empty

/-- Compare byte programs at one fixed signature. -/
abbrev byteInstitution := parInst
  ((Functor.const (Silmaril.Inst.Disc Unit)).obj (Atom Loc UInt8 Empty))
  ((Functor.const (Silmaril.Inst.Disc Unit)).obj (BExpr Loc UInt8)) Observation

/-- Forget only the scratch register. -/
def byteProgram : Shared → ByteProgram
  | .skip => .skip
  | .put x b => .atom (.assign x.id (.val b))
  | .copy x y _ => .atom (.assign x.id (.var y.id))
  | .seq a b => .seq (byteProgram a) (byteProgram b)
  | .par a b => .par (byteProgram a) (byteProgram b)

/-- Choose a scratch register per copy by its path from the root (false left, true right).
The shared frontend expands a copy to a relaxed load followed by a relaxed store. -/
def decodeBytes (scratch : List Bool → Reg) : ByteProgram → Option Shared
  | .skip => some .skip
  | .atom (.assign x (.val b)) => some (.put ⟨x⟩ b)
  | .atom (.assign x (.var y)) => some (.copy ⟨x⟩ ⟨y⟩ (scratch []))
  | .seq a b => do
    return .seq (← decodeBytes (fun p => scratch (false :: p)) a)
      (← decodeBytes (fun p => scratch (true :: p)) b)
  | .par a b => do
    return .par (← decodeBytes (fun p => scratch (false :: p)) a)
      (← decodeBytes (fun p => scratch (true :: p)) b)
  | _ => none

/-- Observe complete results of the lowered command in the given PwT model. -/
def byteObservations (M : PwTInstitution.Model concrete) (α : ThreadId)
    (scratch : List Bool → Reg) (p : ByteProgram) : Set Observation :=
  match decodeBytes scratch p with
  | none => {.unsupported}
  | some s => observations M (embed (PwTInstitution.Sparc.query α s))

/-- Status markers alone never witness a result. -/
def byteAdmits (M : PwTInstitution.Model concrete) (α : ThreadId)
    (scratch : List Bool → Reg) (p : ByteProgram) : Prop :=
  ∃ P, .result P ∈ byteObservations M α scratch p

end Silmaril.Logic.WhileInstitution.PwT
