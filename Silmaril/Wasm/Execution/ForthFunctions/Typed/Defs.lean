module

public import Silmaril.Wasm.Execution.ForthFunctions.Spec
public import Silmaril.Calculi.Forth.Typed.State

/-! # Wasm function signatures as Forth stack effects -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Typed

open Core Validation Silmaril.Calculi

variable {N H : Type}

/-- A known Wasm type, or an opaque cell with no typing guarantee. -/
abbrev Cell := Option CValType

/-- Literal addresses are not certificates of validity in an arbitrary store. -/
def literal : Val → Cell
  | .num n => some (.num n.type)
  | .vec _ => some (.vec .v128)
  | .ref _ => none

def member (s : Core.Store H) : Cell → Val → Prop
  | some t, v => ValOk s v t
  | none, _ => True

/-- Both sides of the effect have the top cell first. -/
def effect (f : Signature) : Forth.Typed.Effect Cell :=
  ⟨f.params.reverse.map some, f.results.reverse.map some⟩

/-- The interface is fixed at linking time. Value typing uses the live store,
so freshly allocated references can flow from one call into another. -/
def system (ready : Entry.Ready H) (s : Core.Store H) : Forth.Typed.Spec Val String Cell where
  cell := member s
  lit := literal
  literal v := by cases v <;> constructor
  flag t := t = some Ty.i32
  prim name e := ∃ f, Resolves ready.instance_ ready.store name f ∧ e = effect f

def signatures (ready : Entry.Ready H) : Forth.Typed.Signatures String Cell :=
  fun name => (resolve? ready.instance_ ready.store name).map effect

/-- Faults from a well-typed invocation can only be Core traps or throws. -/
def raised (st : State H) : Prop :=
  st.world.failure = some .trap ∨
    ∃ a exn, st.world.failure = some (.thrown a) ∧ st.world.store.exns[a]? = some exn

/-- A typed computation can return, raise a Wasm failure or suspend with
well-typed return frames. No termination or host progress is assumed. -/
def Safe (ready : Entry.Ready H) (sig : Forth.Typed.Signatures N Cell) (output : List Cell) :
    Forth.Effects.Result Val N String (World H) → Prop
  | .inl (.ok st) => Forth.Typed.Fits (system ready st.world.store) output st.stack
  | .inl (.error e st) => e = .invalidOperand ∧ raised st
  | .inr c => Forth.Typed.Ready (system ready c.world.store) sig c.state output

end Silmaril.Wasm.Execution.ForthFunctions.Typed
