module

public import Silmaril.Logic.PwTInstitution.Deep.Thms
public import Silmaril.Semantics.While.Syntax.Defs

/-! # Parallel WHILE over the deep PwT alphabet -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.PwT

open Silmaril.Semantics.PwT (Reg Mode ThreadId)
open Silmaril.Semantics.PwT.Frontend (Cell Term Command Names)
open Silmaril.Semantics.While.Syntax (PCmd)
open PwTInstitution (Signature)

/-- Register assignment and shared-memory store are separate leaves. -/
inductive Op where
  | assign (r : Reg) (rhs : Term)
  | load (r : Reg) (x : Cell) (μ : Mode)
  | store (x : Cell) (μ : Mode) (rhs : Term)
  | fence (μ : Mode)
  deriving DecidableEq, Repr

abbrev Program := PCmd Op Term

def Op.command : Op → Command
  | .assign r a => .assign r a
  | .load r x μ => .load r x μ
  | .store x μ a => .store x μ a
  | .fence μ => .fence μ

def Op.rename (f : Names) : Op → Op
  | .assign r a => .assign (f.reg r) (a.rename f)
  | .load r x μ => .load (f.reg r) ⟨f.loc x.id⟩ μ
  | .store x μ a => .store ⟨f.loc x.id⟩ μ (a.rename f)
  | .fence μ => .fence μ

def rename (f : Names) : Program → Program := PCmd.map (Op.rename f) (Term.rename f)

def encode : Command → Program
  | .skip => .skip
  | .assign r a => .atom (.assign r a)
  | .load r x μ => .atom (.load r x μ)
  | .store x μ a => .atom (.store x μ a)
  | .fence μ => .atom (.fence μ)
  | .ite g a b => .ite g (encode a) (encode b)
  | .seq a b => .seq (encode a) (encode b)
  | .par a b => .par (encode a) (encode b)

/-- A loop anywhere, even in an unselected arm, rejects the entire tree. -/
def decode : Program → Option Command
  | .skip => some .skip
  | .atom op => some op.command
  | .seq a b => do return .seq (← decode a) (← decode b)
  | .ite g a b => do return .ite g (← decode a) (← decode b)
  | .whileDo .. => none
  | .par a b => do return .par (← decode a) (← decode b)

def LoopFree : Program → Prop :=
  PCmd.fold True (fun _ => True) And (fun _ => And) (fun _ _ => False) And

/-- Check both vocabularies even in loop bodies. A guard has the support
of a deep test with empty branches. -/
def Scoped (S : Signature) : Program → Prop
  | .skip => True
  | .atom op => PwTInstitution.Deep.Scoped S op.command
  | .seq a b | .par a b => Scoped S a ∧ Scoped S b
  | .ite g a b => PwTInstitution.Deep.Scoped S (.ite g .skip .skip) ∧ Scoped S a ∧ Scoped S b
  | .whileDo g a => PwTInstitution.Deep.Scoped S (.ite g .skip .skip) ∧ Scoped S a

/-- Query parameters travel with the tree so comparisons can vary either parameter. -/
structure Query (S : Signature) where
  thread : ThreadId
  program : Program
  scope : Scoped S program
  complete : Bool

/-- Validate an arbitrary tree against the vocabulary as well as the PwT grammar. -/
def check (S : Signature) (α : ThreadId) (p : Program) (full : Bool) :
    Option (PwTInstitution.Deep.Sentence S) := do
  let c ← decode p
  if h : PwTInstitution.Deep.Scoped S c then some ⟨α, c, h, full⟩ else none

def Query.deep? {S : Signature} (q : Query S) :=
  check S q.thread q.program q.complete

/-- Failure is distinct from a successful translation with no admitted results. -/
def results {S : Signature} (M : PwTInstitution.Model S) (q : Query S) :
    Option (Set Silmaril.Semantics.PwT.Model) :=
  q.deep?.map (PwTInstitution.Deep.results M)

def Satisfies {S : Signature} (M : PwTInstitution.Model S) (q : Query S) : Prop :=
  ∃ K, results M q = some K ∧ K.Nonempty

end Silmaril.Logic.WhileInstitution.PwT
