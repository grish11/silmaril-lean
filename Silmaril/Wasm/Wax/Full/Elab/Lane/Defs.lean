module

public import Silmaril.Wasm.Wax.Full.Elab.Conversion.Defs

@[expose] public section

/-! # The lane API of the elaborator

Typing is split into lanes, which are developed in parallel. A lane lives in its own
`Elab/<Lane>/` module and provides an `ElabLane`: a function that, given the `Hooks` of
the shared dispatcher, elaborates the instructions it owns and **declines** (returns
`none`) every other instruction. The shared dispatcher (`Elab.Body`) handles the core
(the numeric operators and conversions, and the locals lane). It tries the registered
lanes in order (`Elab.Registry`) and reports an instruction that no lane takes,
naming the lane that owns it (`laneOf`).

Rules for a lane:
* Decline before changing any state. Decide from the instruction's shape and from
  reads of the environment (`resolveVariable`, `read`), and only then elaborate.
* Elaborate sub-instructions through `Hooks.elabInstr` and statement sequences through
  `Hooks.elabSeq`. Never call another lane directly.
* Use the shared helpers below for stacks, labels and joins, so that every lane
  agrees on reachability and branch targets.
* Upstream's typer is `src/lib-wax/typing.ml` at commit
  `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`. Each lane cites the functions it
  transcribes.

The lanes and their owners are listed in `docs/projects/wasm-wax-full-lowering.md`
("Typing (T6)").
-/

namespace Silmaril.Wasm.Wax.Full.Elab

/-- `resolve_omitted_valtype`: pin a value's type for an unannotated binding. -/
def resolveOmitted (loc : Loc) (c : Cell) : ElabM IValType := do
  let v : IValType ← match ← getT c with
    | .valtype v => pure v
    | .largeInt => pure i64
    | .number | .int | .int8 | .int16 | .unknown | .error | .collecting _ => pure i32
    | .float => pure f64
    | .null => pure ⟨.ref ⟨true, .none⟩, none⟩
    | .unknownRef => pure ⟨.ref ⟨false, .none⟩, none⟩
  setT c (.valtype v)
  let _ := loc
  return v

def annot (cells : Array Cell) (loc : Loc) : Annot := ⟨cells, loc⟩

/-- The single value of an expression. -/
def one (i : TypedInstr) : ElabM Cell :=
  match i.info.cells.toList with
  | [c] => pure c
  | _ => fail i.info.loc "expected one value"

/-- The lane that owns an instruction this file does not elaborate. -/
def laneOf {ι : Type} : InstrDesc ι → String
  | .block .. | .loop .. | .while_ .. | .if_ .. | .br .. | .brIf .. | .brTable .. | .return_ ..
  | .dispatch .. | .match_ .. | .select .. | .unreachable | .brOnNull .. | .brOnNonNull .. => "control"
  | .call .. | .tailCall .. | .path .. | .labelled .. => "calls"
  | .tryTable .. | .try_ .. | .tryCatch .. | .throw .. | .throwRef .. | .contNew .. | .contBind ..
  | .suspend .. | .resume .. | .resumeThrow .. | .resumeThrowRef .. | .switch .. | .on .. => "handlers"
  | .ifAnnotation .. => "module (conditional compilation)"
  | .hole => "locals (stack holes)"
  | _ => "gc"

/-- `val_lub` on two values for the numeric lane: equal types join; flexible numbers
unify as the arithmetic operators do. Reference joins belong to the gc lane. -/
def joinCells (loc : Loc) (a b : Cell) : ElabM Unit := do
  let ta ← getT a
  let tb ← getT b
  match ta, tb with
  | .valtype x, .valtype y =>
    if x.typ == y.typ then pure ()
    else match x.typ, y.typ with
      | .ref _, .ref _ => fail loc "joining reference types is elaborated by the gc lane"
      | _, _ => fail loc "the branches of this construct have different types"
  | .unknown, _ => mergeT a b tb
  | _, .unknown => mergeT a b ta
  | _, _ => checkNum loc a b

/-- Join a list of exits (each the values delivered at one exit) into result cells. -/
def joinExits (loc : Loc) : List (Array Cell) → ElabM (Array Cell)
  | [] => pure #[]
  | e :: es => do
    for e' in es do
      unless e'.size == e.size do fail loc "the exits of this block deliver different numbers of values"
      for (a, b) in e.toList.zip e'.toList do joinCells loc a b
    return e

def markUnreachable : ElabM Unit := modify fun s => { s with reachable := false }

/-- Check values against target cells (declared types are concrete). -/
def checkValues (loc : Loc) (vals targets : Array Cell) : ElabM Unit := do
  unless vals.size == targets.size do
    fail loc s!"expected {targets.size} values, got {vals.size}"
  for (v, t) in vals.toList.zip targets.toList do
    match ← getT t with
    | .valtype it => check loc v it
    | _ => joinCells loc v t

/-- Deliver values to a label: checked against declared targets, or collected. -/
def deliver (loc : Loc) (l : Label) (vals : Array Cell) : ElabM Unit := do
  let labels := (← get).labels
  match labels.findIdx? (·.name == some l.desc) with
  | none => fail l.loc s!"unknown label `{l.desc}`"
  | some k =>
    let info := labels[k]!
    match info.targets with
    | some ts => do
      checkValues loc vals ts
      modify fun s => { s with labels := s.labels.set k { info with taken := true } }
    | none => modify fun s =>
        { s with labels := s.labels.set k { info with collected := vals :: info.collected, taken := true } }

/-- The shared dispatcher, as seen by a lane. -/
structure Hooks where
  /-- Elaborate one instruction (any lane). -/
  elabInstr : Instr Loc → ElabM TypedInstr
  /-- Elaborate a statement sequence in a fresh scope: the typed statements, the values
  they leave, and whether the end is reachable. -/
  elabSeq : List (Instr Loc) → ElabM (List TypedInstr × Array Cell × Bool)

/-- A lane of the elaborator. -/
structure ElabLane where
  name : String
  /-- Elaborate an owned instruction, or decline with `none` without changing state. -/
  run : Hooks → Instr Loc → ElabM (Option TypedInstr)

end Silmaril.Wasm.Wax.Full.Elab
