module

public import Silmaril.Wasm.Wax.Full.Elab.Conversion.Defs

@[expose] public section

/-! # Elaborating function bodies: the numeric and locals lanes

The instruction dispatcher of the typer (`instruction` in `src/lib-wax/typing.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), restricted to the lanes implemented
so far. Any other instruction is reported with the lane that owns it.

* Numeric lane: literals (`Elab.Literal`), `char` (an `i32`), the `binOp`/`unOp`
  operators (`Elab.Numeric`), and numeric conversions and ascriptions (`Elab.Conversion`).
* Locals lane (`type_variable_access`, `type_let`):
  - `get` of a local or global;
  - `set`, including the compound `x op= e`;
  - `tee` of a local;
  - `let` with and without initializer, one or several bindings, annotated or not;
  - `sequence`, and `nop`.

Local types are always concrete. An annotated binding takes its annotation, and the
initializer is checked against it. An unannotated binding takes the initializer's type
with flexible literals pinned at their default (`resolve_omitted_valtype`). A read of a
variable gets a fresh cell holding its type. Upstream keeps shared base cells
immutable for the same reason.

A function body (`elabFunc`) is a sequence of statements. The values they leave form
the result stack, which is checked against the declared results.

The dispatcher is `partial`: it is executable code whose specification is the
reference implementation and the tests.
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

partial def elabInstr (i : Instr Loc) : ElabM TypedInstr := do
  let loc := i.info
  let mk (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr := .mk d (annot cells loc) i.hints
  match i.desc with
  | .int s => return mk (.int s) #[← fresh (Literal.intType s)]
  | .float s => return mk (.float s) #[← fresh (Literal.floatType s)]
  | .char c => return mk (.char c) #[← fresh (.valtype i32)]
  | .nop => return mk .nop #[]
  | .binOp op a b => do
    let a' ← elabInstr a
    let b' ← elabInstr b
    let c ← typeBinOp op (← one a') (← one b')
    return mk (.binOp op a' b') #[c]
  | .unOp op a => do
    let a' ← elabInstr a
    let c ← typeUnOp op (← one a')
    return mk (.unOp op a') #[c]
  | .cast v typ => do
    let v' ← elabInstr v
    let c ← typeConversion loc (← one v') typ
    return mk (.cast v' typ) #[c]
  | .get x => do
    match ← resolveVariable x with
    | .local_ l => return mk (.get x) #[← fresh (← getT l.cell)]
    | .global _ t => return mk (.get x) #[← fresh (.valtype (← resolveValType x.loc t))]
    | .func _ => fail x.loc "a function used as a value is elaborated by the calls lane"
  | .set x op v => do
    let v' ← elabInstr v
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
    let v' ← elabInstr v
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
    let v' ← elabInstr v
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
    let is' ← is.mapM elabInstr
    return mk (.sequence is') (is'.foldl (fun acc j => acc ++ j.info.cells) #[])
  | d => fail loc s!"not elaborated yet: owned by the {laneOf d} lane"

/-- A function: bind the named parameters, elaborate the statements in a fresh scope,
and check the values they leave against the results. -/
def elabFunc (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (loc : Loc) : ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
  let body' ← body.mapM elabInstr
  let stack := body'.foldl (fun acc j => acc ++ j.info.cells) #[]
  unless stack.size == results.length do
    fail loc s!"the body leaves {stack.size} values, the function returns {results.length}"
  for (c, r) in stack.toList.zip results do
    check loc c (← resolveValType loc r)
  return body'

/-- Run an elaboration from an empty function state. -/
def run {α : Type} (env : ModuleEnv) (k : ElabM α) : Except Diag (α × Store) :=
  (k.run env |>.run {}).map fun (a, s) => (a, s.store)

end Silmaril.Wasm.Wax.Full.Elab
