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
* Control lane (`type_block_construct`, `type_branch`): `do` blocks, `loop`, `if`,
  `while`, `br`, `br_if` to a label without values, `return`, `unreachable` and `?:`.
  Omitted block results are inferred by joining the reachable fall-through with the
  branches to the label. After a branch, `return` or `unreachable` the stack is
  polymorphic, and the end-of-block check is skipped. Block parameters and `br_if`
  with values need stack holes and are reported.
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

mutual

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
  -- Calls lane: direct calls to a declared function; numeric lane: method intrinsics.
  | .call f args => elabCall false f args
  | .tailCall f args => elabCall true f args
  -- Control lane.
  | .unreachable => do markUnreachable; return mk .unreachable #[]
  | .return_ v => do
    let v' ← v.mapM elabInstr
    let vals := (v'.map (·.info.cells)).getD #[]
    checkValues loc vals (← get).returns
    markUnreachable
    return mk (.return_ v') #[]
  | .br l v => do
    let v' ← v.mapM elabInstr
    deliver loc l ((v'.map (·.info.cells)).getD #[])
    markUnreachable
    return mk (.br l v') #[]
  | .brIf l c => do
    let c' ← elabInstr c
    check c.info (← one c') i32
    deliver loc l #[]
    return mk (.brIf l c') #[]
  | .select c a b => do
    let a' ← elabInstr a
    let b' ← elabInstr b
    let c' ← elabInstr c
    check c.info (← one c') i32
    let ca ← one a'
    joinCells loc ca (← one b')
    return mk (.select c' a' b') #[ca]
  | .block l typ body => do
    let (body', res) ← elabBlock l typ false body.desc
    return mk (.block l typ ⟨body', body.loc⟩) res
  | .loop l typ body => do
    let (body', res) ← elabBlock l typ true body.desc
    return mk (.loop l typ ⟨body', body.loc⟩) res
  | .if_ l typ c t e => do
    let c' ← elabInstr c
    check c.info (← one c') i32
    unless typ.params.isEmpty do fail loc "block parameters need stack holes (locals lane)"
    let declared ← typ.results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
    let info : LabelInfo := ⟨l.map (·.desc), if declared.isEmpty then none else some declared.toArray, [], false⟩
    let saved ← get
    modify fun s => { s with labels := info :: s.labels }
    let (t', st, rt) ← elabSeq t.desc
    modify fun s => { s with reachable := true }
    let (e', se, re) ← match e with
      | some e => do let (x, y, z) ← elabSeq e.desc; pure (some ⟨x, e.loc⟩, y, z)
      | none => pure (none, #[], true)
    let info ← match (← get).labels with
      | i :: _ => pure i
      | [] => fail loc "label stack underflow"
    modify fun s => { s with labels := s.labels.tail, locals := saved.locals, reachable := rt || re || info.taken }
    let res ← if declared.isEmpty then do
        let exits := (if rt then [st] else []) ++ (if re then [se] else []) ++ info.collected
        joinExits loc exits
      else do
        if rt then checkValues loc st declared.toArray
        if re then checkValues loc se declared.toArray
        pure declared.toArray
    return mk (.if_ l typ c' ⟨t', t.loc⟩ e') res
  | .while_ l c step body => do
    let c' ← elabInstr c
    check c.info (← one c') i32
    let saved ← get
    modify fun s => { s with labels := ⟨l.map (·.desc), some #[], [], false⟩ :: s.labels }
    let (b', sb, rb) ← elabSeq body.desc
    if rb && !sb.isEmpty then fail loc "a `while` body leaves values"
    let step' ← step.mapM elabInstr
    modify fun s => { s with labels := s.labels.tail, locals := saved.locals, reachable := true }
    return mk (.while_ l c' step' ⟨b', body.loc⟩) #[]
  | d => fail loc s!"not elaborated yet: owned by the {laneOf d} lane"

/-- A call: a direct call to a declared function (`call`/`return_call`), or a numeric
method intrinsic `e.m(…)` (`type_unary_intrinsic_call`, `type_binary_intrinsic_call`). -/
partial def elabCall (tail : Bool) (f : Instr Loc) (args : List (Instr Loc)) : ElabM TypedInstr := do
  let loc := f.info
  let wrap (f' : TypedInstr) (args' : List TypedInstr) (cells : Array Cell) : TypedInstr :=
    .mk (if tail then .tailCall f' args' else .call f' args') ⟨cells, loc⟩ {}
  match f.desc with
  | .get x =>
    match ← resolveVariable x with
    | .func sig => do
      let args' ← args.mapM elabInstr
      let vals := args'.foldl (fun acc a => acc ++ a.info.cells) #[]
      let ps ← sig.params.mapM fun p => do fresh (.valtype (← resolveValType loc p))
      checkValues loc vals ps.toArray
      let rs ← sig.results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
      if tail then
        checkValues loc rs.toArray (← get).returns
        markUnreachable
      let f' : TypedInstr := .mk (.get x) ⟨#[], x.loc⟩ {}
      return wrap f' args' (if tail then #[] else rs.toArray)
    | _ => fail x.loc "calls through references are elaborated by the gc lane"
  | .structGet recv meth =>
    if tail then fail loc "a tail call of an intrinsic is not elaborated yet"
    let unary := ["clz", "ctz", "popcnt", "extend8_s", "extend16_s", "abs", "ceil", "floor",
      "trunc", "nearest", "sqrt", "to_bits", "from_bits"]
    let binary := ["rotl", "rotr", "min", "max", "copysign"]
    if unary.contains meth.desc && args.isEmpty then
      let r' ← elabInstr recv
      let c ← one r'
      let t ← getT c
      let res ← match t, meth.desc with
        | .valtype ⟨.i32, _⟩, "from_bits" => fresh (.valtype f32)
        | .valtype ⟨.i64, _⟩, "from_bits" => fresh (.valtype f64)
        | .valtype ⟨.f32, _⟩, "to_bits" => fresh (.valtype i32)
        | .valtype ⟨.f64, _⟩, "to_bits" => fresh (.valtype i64)
        | .float, "to_bits" | .number, "to_bits" | .largeInt, "to_bits" | .unknown, "to_bits" => do
          setT c (.valtype f64); fresh (.valtype i64)
        | .number, "from_bits" | .int, "from_bits" | .unknown, "from_bits" => do
          setT c (.valtype i32); fresh (.valtype f32)
        | .largeInt, "from_bits" => do setT c (.valtype i64); fresh (.valtype f64)
        | t, m =>
          if ["clz", "ctz", "popcnt", "extend8_s", "extend16_s"].contains m then
            if t == .number || t == .unknown then do setT c .int; pure c
            else if t == .largeInt then do setT c (.valtype i64); pure c
            else if t == .int || isIntVT t then pure c
            else fail meth.loc s!"`{m}` needs an integer receiver"
          else if ["to_bits", "from_bits"].contains m then fail meth.loc s!"invalid receiver for `{m}`"
          else
            if t == .number || t == .unknown || t == .largeInt then do setT c .float; pure c
            else if t == .float || isFloatVT t then pure c
            else fail meth.loc s!"`{m}` needs a float receiver"
      return wrap (.mk (.structGet r' meth) ⟨#[], loc⟩ {}) [] #[res]
    else if binary.contains meth.desc then
      let r' ← elabInstr recv
      let args' ← args.mapM elabInstr
      let [a'] := args' | fail loc s!"`{meth.desc}` takes one argument"
      let c1 ← one r'
      let c2 ← one a'
      let isInt := meth.desc == "rotl" || meth.desc == "rotr"
      let t1 ← getT c1
      let t2 ← getT c2
      if t1.isAbstract && t2.isAbstract then mergeT c1 c2 (if isInt then .int else .float)
      else
        if t1.isAbstract then mergeT c1 c2 t2
        else if t2.isAbstract then mergeT c1 c2 t1
        if isInt then checkInt meth.loc c1 c2 else checkFloat meth.loc c1 c2
      return wrap (.mk (.structGet r' meth) ⟨#[], loc⟩ {}) [a'] #[c1]
    else fail meth.loc s!"not elaborated yet: method `{meth.desc}` is owned by the gc, memory or SIMD lane"
  | _ => fail loc "calls through references are elaborated by the gc lane"

/-- A statement sequence in a fresh scope: the typed statements, the values left, and
whether the end is reachable. -/
partial def elabSeq (body : List (Instr Loc)) : ElabM (List TypedInstr × Array Cell × Bool) := do
  let saved := (← get).locals
  modify fun s => { s with reachable := true }
  let mut out := #[]
  let mut stack := #[]
  for j in body do
    let j' ← elabInstr j
    out := out.push j'
    if (← get).reachable then stack := stack ++ j'.info.cells
  let reach := (← get).reachable
  modify fun s => { s with locals := saved }
  return (out.toList, stack, reach)

/-- A `do` block or `loop`: declared results are checked; omitted ones are inferred by
joining the reachable fall-through and the branches to a block's label. A branch to a
loop's label continues the loop and carries no values. -/
partial def elabBlock (l : Option Label) (typ : FuncType) (isLoop : Bool) (body : List (Instr Loc)) :
    ElabM (List TypedInstr × Array Cell) := do
  unless typ.params.isEmpty do fail (l.map (·.loc) |>.getD ⟨0, 0⟩) "block parameters need stack holes (locals lane)"
  let loc := (l.map (·.loc)).getD ⟨0, 0⟩
  let declared ← typ.results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  let targets : Option (Array Cell) :=
    if isLoop then some #[] else if declared.isEmpty then none else some declared.toArray
  modify fun s => { s with labels := ⟨l.map (·.desc), targets, [], false⟩ :: s.labels }
  let (body', stack, reach) ← elabSeq body
  let info ← match (← get).labels with
    | i :: _ => pure i
    | [] => fail loc "label stack underflow"
  -- After a block: its end is reached by falling through or by a branch to its label.
  -- After a loop: only by falling through (a branch to a loop's label continues it).
  let reachOut := reach || (!isLoop && info.taken)
  modify fun s => { s with labels := s.labels.tail, reachable := reachOut }
  if declared.isEmpty then
    let exits := (if reach then [stack] else []) ++ (if isLoop then [] else info.collected)
    return (body', ← joinExits loc exits)
  else
    if reach then checkValues loc stack declared.toArray
    return (body', declared.toArray)

end

/-- A function: bind the named parameters, elaborate the statements in a fresh scope,
and check the values they leave against the results. -/
def elabFunc (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (loc : Loc) : ElabM (List TypedInstr) := withScope do
  for (n, t) in params do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
  let rets ← results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
  modify fun s => { s with returns := rets.toArray }
  let (body', stack, reach) ← elabSeq body
  if reach then
    unless stack.size == results.length do
      fail loc s!"the body leaves {stack.size} values, the function returns {results.length}"
    checkValues loc stack rets.toArray
  return body'

/-- Run an elaboration from an empty function state. -/
def run {α : Type} (env : ModuleEnv) (k : ElabM α) : Except Diag (α × Store) :=
  (k.run env |>.run {}).map fun (a, s) => (a, s.store)

end Silmaril.Wasm.Wax.Full.Elab
