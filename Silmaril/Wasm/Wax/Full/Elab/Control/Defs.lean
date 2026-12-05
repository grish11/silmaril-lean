module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

@[expose] public section

/-! # The control lane

`type_block_construct` and `type_branch` of `src/lib-wax/typing.ml`
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). This lane covers `do` blocks,
`loop`, `if`, `while`, `br`, `br_if` (with or without values), `return`,
`unreachable` and `?:`.

* Omitted block results are inferred by joining the reachable fall-through with the
  values of branches to the label.
* After a branch, `return` or `unreachable` the stack is polymorphic, and the
  end-of-block check is skipped.
* Block parameters need stack holes, and are reported. `br_if` with values delivers all
  but the last value (its condition) and leaves them on the stack when not taken.
* `br_table`, `dispatch` and `match` are declined; they are still open.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Control

open Elab

/-- A block's result cells: its declared results, or, with omitted results in check
position, the expected type (`check_instruction` fills them in from the context). -/
def declaredResults (loc : Loc) (typ : FuncType) (expected : Option IValType) : ElabM (List Cell) :=
  match typ.results, expected with
  | [], some e => do return [← fresh (.valtype e)]
  | rs, _ => rs.mapM fun r => do fresh (.valtype (← resolveValType loc r))

/-- A block's parameters: the arguments its statement took off the stack
(`Elab.seqWith`), checked against the declared parameter types. The body starts with
values of those types on its stack. -/
def takeArgs (h : Hooks) (loc : Loc) (typ : FuncType) : ElabM (Array Cell) := do
  if typ.params.isEmpty then return #[]
  let args := (← get).blockArgs
  modify fun s => { s with blockArgs := #[] }
  unless args.size == typ.params.length do
    fail loc "a block with parameters takes its arguments off the stack; it cannot be used as an operand"
  let mut entry := #[]
  for (a, p) in args.toList.zip typ.params do
    let t ← resolveValType p.loc p.desc.2
    checkWith h p.loc a t
    entry := entry.push (← fresh (.valtype t))
  return entry

/-- The single result type a block body's trailing value is checked against. -/
def singleResult (declared : List Cell) : ElabM (Option IValType) := do
  match declared with
  | [c] => match ← getT c with
    | .valtype t => return some t
    | _ => return none
  | _ => return none

/-- A `do` block or `loop`: declared results are checked; omitted ones are inferred by
joining the reachable fall-through and the branches to a block's label. A branch to a
loop's label continues the loop and carries no values. -/
def elabBlock (h : Hooks) (l : Option Label) (typ : FuncType) (isLoop : Bool) (body : List (Instr Loc))
    (expected : Option IValType := none) :
    ElabM (List TypedInstr × Array Cell) := do
  let loc := (l.map (·.loc)).getD ⟨0, 0⟩
  let entry ← takeArgs h loc typ
  let declared ← declaredResults loc typ expected
  -- A branch to a loop's label carries its parameters.
  let targets : Option (Array Cell) :=
    if isLoop then some entry else if declared.isEmpty then none else some declared.toArray
  modify fun s => { s with labels := ⟨l.map (·.desc), targets, [], false⟩ :: s.labels }
  let (body', stack, reach) ← h.elabSeqFrom entry (← singleResult declared) body
  let info ← match (← get).labels with
    | i :: _ => pure i
    | [] => fail loc "label stack underflow"
  -- After a block: its end is reached by falling through or by a branch to its label.
  -- After a loop: only by falling through (a branch to a loop's label continues it).
  let reachOut := reach || (!isLoop && info.taken)
  modify fun s => { s with labels := s.labels.tail, reachable := reachOut }
  if declared.isEmpty then
    let exits := (if reach then [stack] else []) ++ (if isLoop then [] else info.collected)
    return (body', ← joinExits h loc exits)
  else
    if reach then checkValues h loc stack declared.toArray
    return (body', declared.toArray)


/-- The lane; with `expected`, its check mode for blocks with omitted results. -/
def elabLane (h : Hooks) (i : Instr Loc) (expected : Option IValType := none) :
    ElabM (Option TypedInstr) := do
  let loc := i.info
  let mk (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr := .mk d (annot cells loc) i.hints
  match i.desc with
  | .unreachable => do markUnreachable; return some <| mk .unreachable #[]
  | .return_ v => do
    let v' ← v.mapM h.elabInstr
    let vals := (v'.map (·.info.cells)).getD #[]
    checkValues h loc vals (← get).returns
    markUnreachable
    return some <| mk (.return_ v') #[]
  | .br l v => do
    let v' ← v.mapM h.elabInstr
    deliver h loc l ((v'.map (·.info.cells)).getD #[])
    markUnreachable
    return some <| mk (.br l v') #[]
  | .brIf l c => do
    -- `br_if 'l (v₁, …, cond)`: the last value is the condition; the others are
    -- delivered to the label and, when the branch is not taken, stay on the stack.
    let c' ← h.elabInstr c
    let cells := c'.info.cells
    let some cond := cells.back? | fail c.info "br_if needs a condition"
    checkWith h c.info cond i32
    let vals := cells.pop
    deliver h loc l vals
    return some <| mk (.brIf l c') vals
  | .select c a b => do
    let a' ← h.elabInstr a
    let b' ← h.elabInstr b
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    let ca ← one a'
    let r ← joinCells h loc ca (← one b')
    return some <| mk (.select c' a' b') #[r]
  | .block l typ body => do
    let (body', res) ← elabBlock h l typ false body.desc expected
    return some <| mk (.block l typ ⟨body', body.loc⟩) res
  | .loop l typ body => do
    let (body', res) ← elabBlock h l typ true body.desc expected
    return some <| mk (.loop l typ ⟨body', body.loc⟩) res
  | .if_ l typ c t e => do
    let entry ← takeArgs h loc typ
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    let declared ← declaredResults loc typ expected
    let single ← singleResult declared
    let info : LabelInfo := ⟨l.map (·.desc), if declared.isEmpty then none else some declared.toArray, [], false⟩
    let saved ← get
    modify fun s => { s with labels := info :: s.labels }
    let (t', st, rt) ← h.elabSeqFrom entry single t.desc
    modify fun s => { s with reachable := true }
    let (e', se, re) ← match e with
      | some e => do let (x, y, z) ← h.elabSeqFrom entry single e.desc; pure (some ⟨x, e.loc⟩, y, z)
      -- Without `else`, the parameters pass through as the results.
      | none => pure (none, entry, true)
    let info ← match (← get).labels with
      | i :: _ => pure i
      | [] => fail loc "label stack underflow"
    modify fun s => { s with labels := s.labels.tail, locals := saved.locals, reachable := rt || re || info.taken }
    let res ← if declared.isEmpty then do
        let exits := (if rt then [st] else []) ++ (if re then [se] else []) ++ info.collected
        joinExits h loc exits
      else do
        if rt then checkValues h loc st declared.toArray
        if re then checkValues h loc se declared.toArray
        pure declared.toArray
    return some <| mk (.if_ l typ c' ⟨t', t.loc⟩ e') res
  | .while_ l c step body => do
    let c' ← h.elabInstr c
    checkWith h c.info (← one c') i32
    let saved ← get
    modify fun s => { s with labels := ⟨l.map (·.desc), some #[], [], false⟩ :: s.labels }
    let (b', sb, rb) ← h.elabSeq body.desc
    if rb && !sb.isEmpty then fail loc "a `while` body leaves values"
    let step' ← step.mapM h.elabInstr
    modify fun s => { s with labels := s.labels.tail, locals := saved.locals, reachable := true }
    return some <| mk (.while_ l c' step' ⟨b', body.loc⟩) #[]
  | _ => return none

def lane : ElabLane := ⟨"control", fun h i => elabLane h i⟩

/-- Check mode (`check_instruction`): a `do` block, `loop` or `if` with omitted results
and no parameters takes the expected type as its result, so its trailing value is
checked against it. -/
def checked (h : Hooks) (e : IValType) (i : Instr Loc) : ElabM (Option TypedInstr) :=
  match i.desc with
  | .block _ typ _ | .loop _ typ _ | .if_ _ typ .. =>
    if typ.params.isEmpty && typ.results.isEmpty then elabLane h i (some e) else pure none
  | _ => pure none

end Silmaril.Wasm.Wax.Full.Elab.Control
