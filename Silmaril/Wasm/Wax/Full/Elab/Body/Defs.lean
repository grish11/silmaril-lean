module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

@[expose] public section

/-! # The shared dispatcher

`instruction` of `src/lib-wax/typing.ml` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). The dispatcher itself handles:
* the numeric lane: literals (`Elab.Literal`), `char` (an `i32`), the operators
  (`Elab.Numeric`), and conversions and ascriptions (`Elab.Conversion`);
* the locals lane (`type_variable_access`, `type_let`): `get` of a local or global,
  `set` including `x op= e`, `tee`, `let` in all its forms, `sequence`, `nop`.

Every other instruction is offered to the registered lanes in order (`Elab.Lane`,
`Elab.Registry`). An instruction no lane takes is reported with its owning lane.

Local types are always concrete:
* an annotated binding takes its annotation, and the initializer is checked against it;
* an unannotated binding takes the initializer's type, with flexible literals pinned
  at their default (`resolve_omitted_valtype`);
* reading a variable gives a fresh cell holding its type.

The dispatcher is `partial`: it is executable code whose specification is the
reference implementation and the tests.
-/

namespace Silmaril.Wasm.Wax.Full.Elab

mutual

partial def elabWith (lanes : List ElabLane) (i : Instr Loc) : ElabM TypedInstr := do
  let loc := i.info
  let mk (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr := .mk d (annot cells loc) i.hints
  -- Offer the instruction to the registered lanes.
  let offer : ElabM TypedInstr := do
    let hooks : Hooks := ⟨elabWith lanes, elabSeqWith lanes⟩
    for l in lanes do
      if let some r ← l.run hooks i then return r
    fail loc s!"not elaborated yet: owned by the {laneOf i.desc} lane"
  match i.desc with
  | .int s => return mk (.int s) #[← fresh (Literal.intType s)]
  | .float s => return mk (.float s) #[← fresh (Literal.floatType s)]
  | .char c => return mk (.char c) #[← fresh (.valtype i32)]
  | .nop => return mk .nop #[]
  | .binOp op a b => do
    let a' ← elabWith lanes a
    let b' ← elabWith lanes b
    let c ← typeBinOp op (← one a') (← one b')
    return mk (.binOp op a' b') #[c]
  | .unOp op a => do
    let a' ← elabWith lanes a
    let c ← typeUnOp op (← one a')
    return mk (.unOp op a') #[c]
  | .cast v typ => do
    let v' ← elabWith lanes v
    let c ← typeConversion loc (← one v') typ
    return mk (.cast v' typ) #[c]
  | .get x => do
    match ← resolveVariable x with
    | .local_ l => return mk (.get x) #[← fresh (← getT l.cell)]
    | .global _ t => return mk (.get x) #[← fresh (.valtype (← resolveValType x.loc t))]
    -- A function used as a value (`ref.func`) belongs to the gc lane.
    | .func _ => offer
  | .set x op v => do
    let v' ← elabWith lanes v
    let cv ← one v'
    let target ← match ← resolveVariable x with
      | .local_ l => match ← getT l.cell with
        | .valtype t => pure t
        | _ => fail x.loc "a local's type is not settled"
      | .global m t => if m then resolveValType x.loc t else fail x.loc s!"global `{x.desc}` is immutable"
      | .func _ => fail x.loc s!"cannot assign to function `{x.desc}`"
    match op with
    | none => check v.info cv target
    | some o => do
      let cx ← fresh (.valtype target)
      let r ← typeBinOp o cx cv
      check o.loc r target
    return mk (.set x op v') #[]
  | .tee x v => do
    let v' ← elabWith lanes v
    match ← resolveVariable x with
    | .local_ l => match ← getT l.cell with
      | .valtype t => do check v.info (← one v') t; return mk (.tee x v') #[← fresh (.valtype t)]
      | _ => fail x.loc "a local's type is not settled"
    | _ => fail x.loc "only a local can be teed"
  | .let_ pats none => do
    for (n, t) in pats do
      if let (some n, some t) := (n, t) then
        let ity ← resolveValType n.loc t
        bindLocal n.desc (← fresh (.valtype ity)) n.loc
    return mk (.let_ pats none) #[]
  | .let_ pats (some v) => do
    let v' ← elabWith lanes v
    let cells := v'.info.cells
    unless cells.size == pats.length do
      fail v.info s!"expected {pats.length} values, the initializer provides {cells.size}"
    let mut pats' := #[]
    for ((n, t), c) in pats.zip cells.toList do
      let ity ← match t with
        | some t => do let ity ← resolveValType v.info t; check v.info c ity; pure ity
        | none => resolveOmitted v.info c
      if let some n := n then bindLocal n.desc (← fresh (.valtype ity)) n.loc
      -- The typed tree records the binding's settled type for the lowering; a type
      -- inferred from an alias-declared value is written with the alias.
      pats' := pats'.push (n, some (t.getD ity.toValType))
    return mk (.let_ pats'.toList (some v')) #[]
  | .sequence is => do
    let is' ← is.mapM (elabWith lanes)
    return mk (.sequence is') (is'.foldl (fun acc j => acc ++ j.info.cells) #[])
  | _ => offer

/-- A statement sequence in a fresh scope: the typed statements, the values left, and
whether the end is reachable. -/
partial def elabSeqWith (lanes : List ElabLane) (body : List (Instr Loc)) : ElabM (List TypedInstr × Array Cell × Bool) := do
  let saved := (← get).locals
  modify fun s => { s with reachable := true }
  let mut out := #[]
  let mut stack := #[]
  for j in body do
    let j' ← elabWith lanes j
    out := out.push j'
    if (← get).reachable then stack := stack ++ j'.info.cells
  let reach := (← get).reachable
  modify fun s => { s with locals := saved }
  return (out.toList, stack, reach)


end

/-- A function: bind the named parameters, elaborate the statements in a fresh scope,
and check the values they leave against the results. -/
def elabFuncWith (lanes : List ElabLane) (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (loc : Loc) : ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
  let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  modify fun s => { s with returns := rets.toArray }
  let (body', stack, reach) ← elabSeqWith lanes body
  if reach then
    unless stack.size == results.length do
      fail loc s!"the body leaves {stack.size} values, the function returns {results.length}"
    checkValues loc stack rets.toArray
  return body'

/-- Run an elaboration from an empty function state. -/
def run {α : Type} (env : ModuleEnv) (k : ElabM α) : Except Diag (α × Store) :=
  (k.run env |>.run {}).map fun (a, s) => (a, s.store)


end Silmaril.Wasm.Wax.Full.Elab
