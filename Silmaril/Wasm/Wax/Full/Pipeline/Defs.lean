module

public import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

/-! # The full Wax compiler pipeline

The driver of `wax` 0.3.0 (`src/bin/main.ml`, `wax_to_wasm`/`wax_to_wat`) as one
composition of the full layer's stages:

1. `frontEnd`: parse, then specialize under `-D` (#7751, #7763).
2. `Lower.lowerModule`: elaborate with the registered lanes and lower to the text module
   (#7730, T6/T8).
3. `Resolve.module_`: resolve to the binary `Output` (#7744, T3), then validate its
   payload with the target validator (`Validate.checkModule`, T5) before anything is
   written: an invalid module is `Error.invalid`, and one the validator does not cover
   is unsupported (owner `T5`).
4. `Binary.outputBytes`: the binary (T2). Alternatively `Wat.renderModule`: WAT (#7744, T4).

A decompiler's tree (`Module DecompInfo`) enters at step 2 through `compileDecomp`, after
its width expectations are erased (`Module.mapInfo DecompInfo.erase`, contract v2).

**Errors are structured.** `Error.unsupported` marks a construct a stage does not
implement yet: the lane that owns it, or a module field. It is distinct from a
rejection (`parse`, `specialize`, `typing`) and from an internal failure of a later
stage. A candidate run (`tests/wax-full/harness.py candidate --unsupported`) counts only
`unsupported` as outside the profile; everything else is a decision to compare with
the reference.
-/

namespace Silmaril.Wasm.Wax.Full.Pipeline

open Target

/-- Why the pipeline did not produce output. -/
inductive Error where
  | parse (e : ParseError)
  | specialize (message : String)
  /-- A type error: the module is rejected, as the reference rejects it. -/
  | typing (message : String)
  /-- Not implemented yet: the owning lane or module field, and the message. -/
  | unsupported (owner : String) (message : String)
  /-- The target validator (T5, `Validate.checkModule`) rejects the emitted module:
  a lowering bug, never emitted. -/
  | invalid (message : String)
  | resolve (message : String)
  | encode (message : String)
  deriving Repr, Inhabited

/-- The markers of an unimplemented construct in the stages' messages:
- the dispatcher's "not elaborated yet: owned by the X lane" and "not lowered yet";
- a lane's "… is elaborated by the X lane", "(X lane)" or "not implemented";
- the module driver's "… not lowered yet (module lane)";
- an unexpanded `..` splice reaching the lowering (the module driver expands splices,
  so this marks a bug).

Everything else is a typing verdict. -/
def classify (message : String) : Error :=
  let has (p : String) : Bool := (message.splitOn p).length > 1
  -- The owner named in the message: "… owned by the X lane", "… by the X lane",
  -- "(X lane)".
  let after (p : String) : Option String :=
    if has p then some (((message.splitOn p).getD 1 "").takeWhile (fun c => c != ' ' && c != ')')).toString
    else none
  let owner := (after "owned by the ").orElse fun _ => (after "by the ").orElse fun _ => after "("
  if has "not elaborated yet" || has "not lowered yet" || has "not implemented" ||
      has "elaborated by the " || has "lowered by the " || has " lane)" ||
      has "reached the lowering unexpanded" then
    .unsupported (owner.getD "lane") message
  else .typing message

def Error.message : Error → String
  | .parse e => s!"{e.loc.start}-{e.loc.stop}: {e.message}"
  | .specialize m | .typing m | .resolve m | .encode m => m
  | .invalid m => s!"invalid output: {m}"
  | .unsupported o m => s!"unsupported ({o}): {m}"

/-- The language options as the stages read them. -/
def moduleOptions (o : Options) : Lower.ModuleOptions :=
  { compactImports := o.featureEnabled .compactImportSection, features := o.features }

def resolveOptions (o : Options) : Resolve.Options :=
  { compactImports := o.featureEnabled .compactImportSection }

/-- `Text_to_binary.Conditional_in_binary`. The reference types every configuration of a
module whose conditionals `-D` leaves unresolved, then refuses to emit them in binary:
such a module is always rejected for binary output. The lowering does not handle
conditionals yet, and reports the first one it meets as unsupported, owned by the
module (conditional-compilation) lane. For binary output that report is replaced by the
reference's verdict, a rejection. A type error met before the conditional is reported
as itself, also a rejection. -/
def conditionalInBinary : Error → Error
  | .unsupported "module" m =>
    if (m.splitOn "conditional").length > 1 then
      .resolve "Conditional annotations cannot be emitted to the WebAssembly binary format."
    else .unsupported "module" m
  | e => e

/-- The target validator on the resolved payload (`Validate.checkModule`, T5), before
any bytes are written: an invalid module is an `invalid` error, and a module the
validator does not cover is unsupported (owner `T5`), so nothing unvalidated is
emitted. -/
def validate (cd : Bool) (out : Output) : Except Error Unit :=
  match Validate.checkModule out.payload cd with
  | .ok => .ok ()
  | .invalid msg => .error (.invalid msg)
  | .outOfScope msg => .error (.unsupported "T5" s!"not validated: {msg}")

/-- Steps 2–3 on a parsed module, validated. -/
def toOutput (o : Options) (m : Module Loc) : Except Error Output := do
  let t ← (Lower.lowerModule m (moduleOptions o)).mapError (conditionalInBinary ∘ classify)
  let out ← (Resolve.module_ (resolveOptions o) t).mapError .resolve
  validate (Lower.customDescriptorsOn m (moduleOptions o)) out
  return out

/-- Steps 2 and 4 (WAT) on a parsed module. -/
def toWat (o : Options) (mode : Wat.Mode) (m : Module Loc) : Except Error String := do
  let t ← (Lower.lowerModule m (moduleOptions o)).mapError classify
  (Wat.renderModule mode t).mapError .encode

/-! ## Unresolved conditionals as WAT

Upstream types every configuration of a module whose conditionals `-D` leaves open, and
prints the survivors as `(@if …)` in Wax WAT (`-f wat`). With `--desugar` (plain WAT)
it refuses them. Here the configurations are enumerated (`Conditions`): the
combinations of the condition variables' regions (booleans; strings by equality with
their constants; versions in the dense order of their constants), one per distinct
vector of guard outcomes. Each is applied by rewriting every open condition to its
value and specializing (`Preprocess.specialize`), then type-checked through the whole
lowering, identical specializations once. The first failing configuration's error is
the verdict. An ill-formed condition (a variable at two kinds, an ordered string
comparison, …) is upstream's error. Too many combinations or guard outcomes is a
resource exit, reported as unsupported; this is not claimed to be where upstream
truncates its own exploration.
Only then is the unresolved module lowered, with its conditionals as `moduleIf` and
`Instr.ifAnnotation`. -/

/-- The direct sub-instructions of an instruction: operands and bodies, in source order
(the positions `InstrDesc.mapInfo` maps). -/
def instrChildren : InstrDesc Loc → List (Instr Loc)
  | .block _ _ x2 => x2.desc
  | .loop _ _ x2 => x2.desc
  | .while_ _ x1 x2 x3 => [x1] ++ x2.toList ++ x3.desc
  | .if_ _ _ x2 x3 x4 => [x2] ++ x3.desc ++ (((x4).map (·.desc)).getD [])
  | .tryTable _ _ _ x3 => x3.desc
  | .try_ _ _ x2 x3 x4 => x2.desc ++ x3.flatMap (·.2.desc) ++ (((x4).map (·.desc)).getD [])
  | .tryCatch _ _ x2 x3 => x2.desc ++ x3.flatMap (fun | .mk _ _ _ b => b.desc)
  | .unreachable => []
  | .nop => []
  | .hole => []
  | .null => []
  | .get _ => []
  | .path _ _ => []
  | .set _ _ x2 => [x2]
  | .tee _ x1 => [x1]
  | .call x0 x1 => [x0] ++ x1
  | .tailCall x0 x1 => [x0] ++ x1
  | .labelled _ x1 => [x1]
  | .char _ => []
  | .string _ _ => []
  | .int _ => []
  | .float _ => []
  | .cast x0 _ => [x0]
  | .castDesc x0 _ x2 => [x0] ++ [x2]
  | .test x0 _ => [x0]
  | .nonNull x0 => [x0]
  | .struct _ x1 => x1.filterMap (·.2)
  | .structDefault _ => []
  | .structDesc x0 x1 => [x0] ++ x1.filterMap (·.2)
  | .structDefaultDesc x0 => [x0]
  | .structGet x0 _ => [x0]
  | .getDescriptor x0 => [x0]
  | .structSet x0 _ x2 => [x0] ++ [x2]
  | .array _ x1 x2 => [x1] ++ [x2]
  | .arrayDefault _ x1 => [x1]
  | .arrayFixed _ x1 => x1
  | .arraySegment _ _ x2 x3 => [x2] ++ [x3]
  | .arrayGet x0 x1 => [x0] ++ [x1]
  | .arraySet x0 x1 x2 => [x0] ++ [x1] ++ [x2]
  | .binOp _ x1 x2 => [x1] ++ [x2]
  | .unOp _ x1 => [x1]
  | .let_ _ x1 => x1.toList
  | .br _ x1 => x1.toList
  | .brIf _ x1 => [x1]
  | .brTable _ x1 => [x1]
  | .dispatch x0 _ _ x3 => [x0] ++ x3.flatMap (·.2.desc)
  | .match_ x0 x1 x2 => [x0] ++ x1.flatMap (·.2.desc) ++ x2.desc
  | .brOnNull _ x1 => [x1]
  | .brOnNonNull _ x1 => [x1]
  | .brOnCast _ _ x2 => [x2]
  | .brOnCastFail _ _ x2 => [x2]
  | .brOnCastDescEq _ _ x2 x3 => [x2] ++ [x3]
  | .brOnCastDescEqFail _ _ x2 x3 => [x2] ++ [x3]
  | .throw _ x1 => x1
  | .throwRef x0 => [x0]
  | .contNew _ x1 => [x1]
  | .contBind _ _ x2 => x2
  | .suspend _ x1 => x1
  | .resume _ _ x2 => x2
  | .resumeThrow _ _ _ x3 => x3
  | .resumeThrowRef _ _ x2 => x2
  | .switch _ _ x2 => x2
  | .on x0 _ => [x0]
  | .return_ x0 => x0.toList
  | .sequence x0 => x0
  | .select x0 x1 x2 => [x0] ++ [x1] ++ [x2]
  | .ifAnnotation _ x1 x2 => x1.desc ++ (((x2).map (·.desc)).getD [])


/-- The statement-level conditionals `-D` leaves open, at any depth: each condition, and
whether a branch binds with `let` directly (upstream's `let_in_conditional`). -/
partial def instrConds (i : Instr Loc) : List (Cond × Bool) :=
  let own := match i.desc with
    | .ifAnnotation c t e =>
      -- Only a binding that introduces a name; an anonymous `_ = e` (a drop) is allowed.
      let lets (b : List (Instr Loc)) := b.any fun s => match s.desc with
        | .let_ pats _ => pats.any (·.1.isSome)
        | _ => false
      [(c, lets t.desc || ((e.map (lets ·.desc)).getD false))]
    | _ => []
  own ++ (instrChildren i.desc).flatMap instrConds

/-- The statement-level conditionals of a module's function bodies and initializers. -/
partial def bodyConds (m : Module Loc) : List (Cond × Bool) :=
  m.flatMap fun f => match f.desc with
    | .func _ _ _ (_, body) _ => body.flatMap instrConds
    | .global _ _ _ init _ => instrConds init
    | .conditional _ th el => bodyConds th.desc ++ ((el.map (bodyConds ·.desc)).getD [])
    | _ => []

/-- Every condition a module leaves open, by the same traversal that applies a
configuration (`Conditions.mapModuleM`). -/
def openConds (m : Module Loc) : List Cond := Conditions.collect m

/-- A module-wide annotation inside a conditional field, as upstream reports it
(`feature_declaration_in_conditional`, `module_name_in_conditional`, from
`apply_declared_features`). It is applied to the module after `-D` specialization, as
upstream's is: a branch `-D` selects has been spliced into the top level, where its
annotation applies, and a dropped one is gone; only conditionals left open count. -/
partial def annotationInConditional (m : Module Loc) : Option String :=
  m.findSome? fun f => match f.desc with
    | .conditional _ th el => inBranch th.desc <|> (el.bind (inBranch ·.desc))
    | _ => none
where
  inBranch (fs : Module Loc) : Option String :=
    fs.findSome? fun f => match f.desc with
      | .moduleAnnotation attrs => attrs.findSome? fun a =>
        if a.name == "feature" then
          some "A '#![feature = \"…\"]' declaration states a fact about the whole module and must appear at the top level, not inside a conditional."
        else if a.name == "module" then
          some "A '#![module = \"…\"]' name annotation applies to the whole module and must appear at the top level, not inside a conditional."
        else none
      | .conditional _ th el => inBranch th.desc <|> (el.bind (inBranch ·.desc))
      | _ => none

/-- Type-check every configuration of `m`'s open conditionals, returning the variables and
the configurations. A `let` directly inside a surviving statement-level branch is
rejected first, as upstream rejects it. -/
def checkConfigurations (o : Options) (m : Module Loc) :
    Except Error (Conditions.Vars × List Conditions.Config) := do
  if let some msg := annotationInConditional m then throw (.typing msg)
  if (bodyConds m).any (·.2) then
    throw (.typing "A let binding is not allowed inside a conditional annotation; declare the local before the conditional.")
  let conds := openConds m
  if conds.isEmpty then return ([], [])
  let vars ← (conds.foldlM Conditions.scan []).mapError .typing
  let configs ← match Conditions.configurations vars conds with
    | .ok cs => pure cs
    | .error (.budget n) => throw (.unsupported "module"
        s!"{n} region combinations exceed the enumeration budget of 262144 (resource exit, module lane)")
    | .error (.cap n) => throw (.unsupported "module"
        s!"more than 4096 distinct guard outcomes ({n} found before stopping); not explored (resource exit, module lane)")
  let mut seen : List (Module Loc) := []
  for ρ in configs do
    -- A non-empty environment makes `specialize` evaluate the now constant conditions.
    let mc ← (specialize [("<configuration>", .bool true)] (Conditions.apply vars ρ m)).mapError .specialize
    if seen.contains mc then continue
    seen := mc :: seen
    discard <| (Lower.lowerModule mc (moduleOptions o)).mapError classify
  return (vars, configs)

/-! ## The stitched output, validated per configuration

Upstream lowers a module with open conditionals once: each branch from the run that owns
it, the code outside the branches from the primary run (`Cond_plan`). It then validates
that stitched output in every configuration, so code outside the branches that depends
on a declaration the branches make differently is rejected (`fn f() { let x = h(); }`
with `h` returning `i64` in one branch and `i32` in the other: "Type mismatch …,
reachable when not $p"). Here the combined lowering plays the stitched output's part,
and each configuration's text (its `(@if …)` resolved, `specializeText`) is resolved and
validated (`Validate.checkModule`, T5). -/

/-- A text condition as a source condition, to evaluate it in a configuration. -/
partial def ofTextCond : Text.Cond → Cond
  | .var n => .var ⟨n, ⟨0, 0⟩⟩
  | .string b => .string ⟨b, ⟨0, 0⟩⟩
  | .version a b c => .version a b c
  | .and cs => .and (cs.map ofTextCond)
  | .or cs => .or (cs.map ofTextCond)
  | .not c => .not (ofTextCond c)
  | .cmp op a b =>
    .cmp (match op with | .eq => .eq | .ne => .ne | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge)
      (ofTextCond a) (ofTextCond b)

/-- A text module with every `(@if …)` resolved by `decide`, its branch spliced in. -/
partial def specializeText (decide : Text.Cond → Bool) (m : Text.Module) : Text.Module :=
  { m with fields := fields m.fields }
where
  instrs (is : List TInstr) : List TInstr := is.flatMap instr
  instr : TInstr → List TInstr
    | .ifAnnotation c t e => if decide c then instrs t else instrs (e.getD [])
    | .block l t b => [.block l t (instrs b)]
    | .loop l t b => [.loop l t (instrs b)]
    | .if l t a b => [.if l t (instrs a) (instrs b)]
    | .tryTable l t cs b => [.tryTable l t cs (instrs b)]
    | .try l t b cs ca => [.try l t (instrs b) (cs.map fun (x, b) => (x, instrs b)) (ca.map instrs)]
    | .hinted h i => (instr i).map (.hinted h)
    | i => [i]
  fields (fs : List Text.ModuleField) : List Text.ModuleField :=
    fs.flatMap fun
      | .moduleIf c t e => if decide c then fields t else fields (e.getD [])
      | .func id ty ls b ex p => [.func id ty ls (instrs b) ex p]
      | f => [f]

/-- Validate the stitched output `t` in every configuration. A configuration where it
does not resolve or validate is a rejection, as upstream's per-configuration
validation; a payload the validator does not cover is unsupported. -/
def checkStitched (o : Options) (m : Module Loc) (vars : Conditions.Vars)
    (configs : List Conditions.Config) (t : Text.Module) : Except Error Unit := do
  let cd := Lower.customDescriptorsOn m (moduleOptions o)
  for ρ in configs do
    let tm := specializeText (fun c => Conditions.eval vars ρ (ofTextCond c)) t
    let out ← (Resolve.module_ (resolveOptions o) tm).mapError fun e =>
      .typing s!"in a configuration of the conditionals: {e}"
    match Validate.checkModule out.payload cd with
    | .ok => pure ()
    | .invalid msg => throw (.typing s!"in a configuration of the conditionals: {msg}")
    | .outOfScope msg => throw (.unsupported "T5" s!"not validated: {msg}")

/-- A heap type with its source locations erased. -/
def eraseHeap : HeapType → HeapType
  | .type_ i => .type_ (.noLoc i.desc)
  | .exact i => .exact (.noLoc i.desc)
  | h => h

/-- A value type with its source locations erased. -/
def eraseVal : ValType → ValType
  | .ref r => .ref { r with typ := eraseHeap r.typ }
  | .alias n => .alias (.noLoc n.desc)
  | t => t

/-- A function type with locations and parameter names erased: what a use is typed by. -/
def eraseFunc (t : FuncType) : FuncType :=
  { params := t.params.map fun p => .noLoc (none, eraseVal p.desc.2), results := t.results.map eraseVal }

/-- What a use of a declaration is typed by, with locations erased, or `none` where it is
not compared (type definitions, imports, a global whose type is inferred): such a
declaration is never treated as interchangeable with another of the same name. -/
def declHeader : ModuleField Loc → Option String
  | .func _ t s _ _ => some s!"func {repr (t.map (·.desc))} {repr (s.map eraseFunc)}"
  | .tag _ t s _ => some s!"tag {repr (t.map (·.desc))} {repr (s.map eraseFunc)}"
  | .global _ mu (some t) _ _ => some s!"global {mu} {repr (eraseVal t)}"
  | .memory _ a _ p sh _ _ => some s!"memory {repr a} {repr p} {sh}"
  | .table _ a r _ _ _ => some s!"table {repr a} {repr (eraseVal (.ref r))}"
  | .elem _ r _ _ _ => some s!"elem {repr (eraseVal (.ref r))}"
  | .data .. => some "data"
  | .typeAlias _ t => some s!"alias {repr (eraseVal t)}"
  | _ => none

/-- The declarations a module makes (functions, globals, tags, memories, tables,
segments, types and aliases, imported ones included), each with its `declHeader`, with
conditional branches flattened. -/
partial def declarations (m : Module Loc) : List (String × Option String) :=
  m.flatMap fun f => match f.desc with
    | .func n .. | .global n .. | .tag n .. | .memory n .. | .table n .. | .elem n ..
    | .typeAlias n _ => [(n.desc, declHeader f.desc)]
    | .data (some n) .. => [(n.desc, declHeader f.desc)]
    | .type_ r => r.map ((·.desc.1.desc, none))
    | .import_ _ d => [(d.desc.id.desc, none)]
    | .importGroup _ ds => ds.map ((·.desc.id.desc, none))
    | .conditional _ th el => declarations th.desc ++ ((el.map (declarations ·.desc)).getD [])
    | _ => []

/-- Whether some name is declared more than once with declarations a use could tell
apart: different headers, or a declaration `declHeader` does not compare. Declarations
with one header type every use alike, whichever is selected. -/
def distinguishedDuplicate (m : Module Loc) : Bool :=
  let ds := declarations m
  ds.any fun (n, h) =>
    let hs := (ds.filter (·.1 == n)).map (·.2)
    hs.length > 1 && (hs.any (·.isNone) || hs.any (· != h))

/-- Whether the combined lowering is known to stitch as upstream does, so that its
failure in a configuration is upstream's rejection. Upstream lowers each branch in the
run that owns it and the code outside branches in the primary run (`Cond_plan`); the
combined lowering here approximates that with branch scopes and a then-first union
(`Lower.branchScope`). The two agree when no name is declared twice with declarations a use could tell apart
(`distinguishedDuplicate`), or when the only
conditional field is a single top-level one whose then-branch the primary run takes
(its condition holds in some configuration) and there is no statement-level
conditional: the code outside it is then typed with the then-branch's declarations, and
each branch with its own. Otherwise (correlated sibling guards, statement guards in
shared code, an inconsistent then-branch) the stitching may differ from upstream's. -/
def stitchingMatches (m : Module Loc) (vars : Conditions.Vars) (configs : List Conditions.Config) : Bool :=
  if !distinguishedDuplicate m then true else
  let conditionals := m.filterMap fun f => match f.desc with
    | .conditional c th el => some (c, th, el)
    | _ => none
  match conditionals with
  | [(c, th, el)] =>
    (bodyConds m).isEmpty &&
      !(th.desc.any (·.desc matches .conditional ..)) &&
      !((el.map (·.desc.any (·.desc matches .conditional ..))).getD false) &&
      configs.any (Conditions.eval vars · c)
  | _ => false

/-- A module with open conditionals: every configuration type-checked, the combined
lowering, and that output validated in every configuration. -/
def lowerConditional (o : Options) (m : Module Loc) : Except Error Text.Module := do
  let (vars, configs) ← checkConfigurations o m
  -- Every configuration is well typed, but the combined lowering elaborates all
  -- branches over the union of their declarations. Its failure proves nothing about
  -- where the fault is: the observed case is a branch contradictory guards make
  -- unreachable (`#[if(a)] { #[if(not(a))] { … } }`), but the union context could also
  -- lose a guard-dependent binding or type. So it is never a verdict here.
  let t ← match Lower.lowerModule m (moduleOptions o) with
    | .ok t => pure t
    | .error msg => match classify msg with
      | .typing msg => throw (.unsupported "module"
          s!"combined conditional lowering failed after each configuration type-checked: {msg} (module lane)")
      | e => throw e
  -- The stitched output is upstream's, and its rejection upstream's, only when this
  -- stitching is known to be upstream's (`stitchingMatches`). Otherwise neither outcome
  -- is decided: a failure may be a wrong rejection, and a pass may still select a
  -- different branch's declaration than upstream's owner runs (a subtype result, say,
  -- giving a local a different type), so the output could differ.
  let agrees := stitchingMatches m vars configs
  match checkStitched o m vars configs t with
  | .error (.typing msg) =>
    if agrees then throw (.typing msg)
    else throw (.unsupported "module"
      s!"the combined output is invalid in a configuration ({msg}), and its stitching may differ from upstream's owner runs; not decided (module lane)")
  | .error e => throw e
  | .ok () =>
    unless agrees do
      throw (.unsupported "module"
        "a name is declared in several conditional branches, and the declaration each use selects may differ from upstream's owner runs; owner-run selection is not implemented (module lane)")
  return t

/-- **Wax bytes → WebAssembly binary.** -/
def compile (o : Options) (src : ByteArray) : Except Error ByteArray := do
  let m ← (frontEnd o src).mapError fun
    | .parse e => .parse e
    | .specialize s => .specialize s
  unless (openConds m).isEmpty do
    -- Upstream types and validates every configuration, then refuses to emit a module
    -- that still has conditionals (`Conditional_in_binary`): an error in a
    -- configuration comes first, and the refusal holds whatever the exploration covers.
    match lowerConditional o m with
    | .error e@(.typing _) => throw e
    | _ => throw (.resolve "Conditional annotations cannot be emitted to the WebAssembly binary format.")
  let out ← toOutput o m
  (Binary.outputBytes out).mapError .encode

/-- **Wax bytes → WAT** (`-f wat`). `plain` is reassemblable WAT (`--desugar`), which
refuses open conditionals; `wax` keeps the Wax WAT extensions, `(@if …)` included. -/
def compileWat (o : Options) (mode : Wat.Mode) (src : ByteArray) : Except Error String := do
  let m ← (frontEnd o src).mapError fun
    | .parse e => .parse e
    | .specialize s => .specialize s
  if (openConds m).isEmpty then return ← toWat o mode m
  if mode == .plain then
    -- As in binary, an error in a configuration comes before the refusal.
    match lowerConditional o m with
    | .error e@(.typing _) => throw e
    | _ => throw (.resolve "A conditional annotation cannot be desugared to plain WebAssembly text.")
  let t ← lowerConditional o m
  (Wat.renderModule mode t).mapError .encode

/-- A decompiler's module: erase the width expectations, then compile. -/
def compileDecomp (o : Options) (m : Module DecompInfo) : Except Error ByteArray := do
  let out ← toOutput o (m.mapInfo DecompInfo.erase)
  (Binary.outputBytes out).mapError .encode

end Silmaril.Wasm.Wax.Full.Pipeline
