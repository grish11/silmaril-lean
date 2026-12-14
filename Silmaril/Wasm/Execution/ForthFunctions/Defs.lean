module

public import Silmaril.Calculi.Forth.Effects.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.Execution.Core.Exec.ValCheck
public import Silmaril.Wasm.SingleThreaded.Exec.CheckedRun
public import Silmaril.Wasm.SingleThreaded.Exec.InvokeRun

/-! # Forth primitives supplied by a Core WebAssembly module -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions

open Core Validation SingleThreaded
open Silmaril.Calculi.Forth

variable {H N : Type}

/-- Publish only a successful, stopped initialization. The frame belongs to the
allocated instance and the store already includes segment and start effects. -/
def start? (o : GrowOracle) (fuel : Nat) (input : Entry.ModuleInput H) : Option (Entry.Ready H) :=
  match Exec.runChecked? o fuel input.store input.module_ input.imports with
  | some (c, true, some (.values [])) => some ⟨c.store, c.frame.module⟩
  | _ => none

/-- Expanded runtime type in Wasm declaration order. -/
structure Signature where
  address : Nat
  params : List CValType
  results : List CValType

/-- Lookup in the fixed instance and the *current* store, including re-exports. -/
def resolve? (mi : ModuleInst) (s : Core.Store H) (name : String) : Option Signature := do
  let a ← Game.Accept.exportFunc? mi name
  let f ← s.funcs[a]?
  let .func ps rs ← f.type.expand? | none
  return ⟨a, ps.toList, rs.toList⟩

/-- Extra information for a Wasm failure, carried alongside Forth's fault tag. -/
inductive Failure where
  | trap
  | thrown (address : Nat)
  deriving DecidableEq, Repr

structure World (H : Type) where
  store : Core.Store H
  failure : Option Failure := none

abbrev State (H : Type) := Effects.Store Val (World H)
abbrev Answer (H : Type) := Effects.Reply Val (World H)
abbrev Rules (N : Type) := Effects.Rules Val N String

/-- Expose each function export as a Forth dictionary word. More elaborate
dictionaries can use the same primitive names in their own bodies. -/
def exportRules (mi : ModuleInst) (test : Val → Bool) : Rules String where
  dict name := (Game.Accept.exportFunc? mi name).map fun _ => [.prim name]
  test := test

structure Call where
  target : Signature
  args : List Val
  tail : List Val

/-- Consume a top-first prefix, checking it in parameter order. Rejected
requests have no effects. No check or copy of the suffix is needed. -/
def prepare (mi : ModuleInst) (name : String) (st : State H) : Except Fault Call :=
  match resolve? mi st.world.store name with
  | none => .error .unknown
  | some f =>
    let top := st.stack.take f.params.length
    if top.length < f.params.length then .error .underflow
    else if valsOk? st.world.store top.reverse f.params then
      .ok ⟨f, top.reverse, st.stack.drop f.params.length⟩
    else .error .invalidOperand

/-- A Wasm failure consumes the arguments and retains the final store.
In particular, a thrown address refers to that store. -/
def answer (tail : List Val) (s : Core.Store H) : Core.Result → Answer H
  | .values vs => .ok ⟨vs.reverse ++ tail, ⟨s, none⟩⟩
  | .trap => .error .invalidOperand ⟨tail, ⟨s, some .trap⟩⟩
  | .throw a => .error .invalidOperand ⟨tail, ⟨s, some (.thrown a)⟩⟩

/-- No reply on fuel exhaustion or a host callout. -/
def handler (o : GrowOracle) (mi : ModuleInst) (fuel : Nat) :
    Effects.HandlerM Option Val String (World H) := fun name st =>
  match prepare mi name st with
  | .error e => some (.error e st)
  | .ok c =>
    match Exec.runInvoke? o fuel st.world.store c.target.address c.args with
    | some (final, true, some r) => some (answer c.tail final.store r)
    | _ => none

/-- Run the same Forth dictionary and code against any ready instance.
The two budgets count Forth transitions and Wasm steps per request. -/
def run? (rules : Rules N) (o : GrowOracle) (ready : Entry.Ready H)
    (steps fuel : Nat) (ws : Code Val N String) (stack : List Val) :
    Option (Effects.Result Val N String (World H)) :=
  Effects.runM rules (handler o ready.instance_ fuel) steps
    (.start ws stack ⟨ready.store, none⟩)

end Silmaril.Wasm.Execution.ForthFunctions
