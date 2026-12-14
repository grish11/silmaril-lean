module

public import Silmaril.Logic.PwTInstitution.Thms
public import Silmaril.Semantics.PwT.Frontend.Thms

/-! # Queries about deep PwT commands in the fixed physical world -/

@[expose] public section

namespace Silmaril.Logic.PwTInstitution.Deep

open CategoryTheory Silmaril.Semantics
open PwT.Frontend (Command Cell)

variable {S T : Signature}

/-- Event identifiers are physical. Only source registers and cells are bound. -/
def names (f : S ⟶ T) : PwT.Frontend.Names :=
  { reg := resolve f.reg, loc := resolve f.loc }

def Scoped (S : Signature) (c : Command) : Prop :=
  (∀ r ∈ c.regs, S.regs r = true) ∧ (∀ x ∈ c.cells.map Cell.id, S.locs x = true)

instance (S : Signature) (c : Command) : Decidable (Scoped S c) := by
  unfold Scoped
  infer_instance

structure Sentence (S : Signature) where
  thread : PwT.ThreadId
  command : Command
  scope : Scoped S command
  complete : Bool

def ofCommand (α : PwT.ThreadId) (c : Command) (complete : Bool) : Sentence concrete :=
  ⟨α, c, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, complete⟩

/-- Include every statement of the fixed-location Coq language. -/
def embed (φ : PwTInstitution.Sentence S) : Sentence S :=
  ⟨φ.thread, .ofStmt φ.stmt, by
    rw [Scoped, (PwT.Frontend.source_support φ.stmt).1,
      (PwT.Frontend.source_support φ.stmt).2.1]
    exact φ.scope, φ.complete⟩

def results (M : Model S) (φ : Sentence S) : Set PwT.Model :=
  {P | P ∈ M.candidates ∧
    PwT.Frontend.Result φ.thread (φ.command.rename (names M.binding)) P ∧
    (φ.complete = true → P.Complete)}

def Satisfies (M : Model S) (φ : Sentence S) : Prop := (results M φ).Nonempty

end Silmaril.Logic.PwTInstitution.Deep
