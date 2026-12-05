module

public import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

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
it refuses them. Here the configurations are enumerated: every truth assignment of the
condition variables, each specialized (`Preprocess.specialize`) and type-checked through
the whole lowering. The first failing configuration's error is the verdict. Only then is
the unresolved module lowered, with its conditional fields as `moduleIf` (`Lower.Module`).

Enumeration is exact when the conditions are boolean combinations of variables
(`var`, `and`, `or`, `not`): any assignment is a configuration. A condition that compares
a value (`target = "wasi"`, a version) would need upstream's solver to rule out
impossible combinations, so it is reported as unsupported, as are more than 8 variables. -/

/-- The variables of a boolean condition, or `none` when it compares values. -/
partial def condVars : Cond → Option (List String)
  | .var n => some [n.desc]
  | .and cs | .or cs => (cs.mapM condVars).map List.flatten
  | .not c => condVars c
  | _ => none

/-- The conditions a module leaves open at module level: conditional fields, at any
depth, and the guards of attributes (`#[export = …, if(…)]`). -/
partial def moduleConds (m : Module Loc) : List Cond :=
  m.flatMap fun f =>
    let guards (attrs : List Attribute) : List Cond := attrs.filterMap (·.guard.map (·.desc))
    match f.desc with
    | .conditional c th el => c :: moduleConds th.desc ++ ((el.map (moduleConds ·.desc)).getD [])
    | .func _ _ _ _ a | .global _ _ _ _ a | .tag _ _ _ a | .memory _ _ _ _ _ _ a | .data _ _ _ a
    | .table _ _ _ _ _ a | .elem _ _ _ _ a => guards a
    | .import_ _ d => guards d.desc.attributes
    | .importGroup _ ds => ds.flatMap (guards ·.desc.attributes)
    | _ => []

/-- `-D` bindings for the `k`-th truth assignment of `vars`. -/
def assignment (vars : List String) (k : Nat) : List (String × CondValue) :=
  vars.zipIdx.map fun (v, i) => (v, .bool (k / 2 ^ i % 2 == 1))

/-- Type-check every configuration of `m`'s open conditionals. -/
def checkConfigurations (o : Options) (m : Module Loc) : Except Error Unit := do
  let conds := moduleConds m
  if conds.isEmpty then return
  let some vars := (conds.mapM condVars).map (·.flatten.eraseDups)
    | throw (.unsupported "module" "conditions that compare values are not explored yet (module lane)")
  if vars.length > 8 then
    throw (.unsupported "module" s!"{vars.length} condition variables are more than the 8 explored (module lane)")
  for k in [0:2 ^ vars.length] do
    let mc ← (specialize (assignment vars k) m).mapError .specialize
    discard <| (Lower.lowerModule mc (moduleOptions o)).mapError classify

/-- **Wax bytes → WebAssembly binary.** -/
def compile (o : Options) (src : ByteArray) : Except Error ByteArray := do
  let m ← (frontEnd o src).mapError fun
    | .parse e => .parse e
    | .specialize s => .specialize s
  unless (moduleConds m).isEmpty do
    -- Upstream types every configuration, then refuses to emit a module that still has
    -- conditionals (`Conditional_in_binary`): a configuration's type error comes
    -- first, and the refusal holds whatever the exploration covers.
    match checkConfigurations o m with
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
  if (moduleConds m).isEmpty then return ← toWat o mode m
  if mode == .plain then
    -- As in binary, upstream types every configuration before refusing: a
    -- configuration's type error comes first.
    match checkConfigurations o m with
    | .error e@(.typing _) => throw e
    | _ => throw (.resolve "A conditional annotation cannot be desugared to plain WebAssembly text.")
  checkConfigurations o m
  -- Every configuration is well typed, but the lowering elaborates every branch,
  -- including one no configuration reaches (`#[if(a)] { #[if(not(a))] { … } }`).
  -- Upstream prints such a branch as it is; an error there is not a verdict here.
  match toWat o mode m with
  | .error (.typing msg) =>
    throw (.unsupported "module" s!"a branch no configuration reaches is not lowered yet: {msg} (module lane)")
  | r => r

/-- A decompiler's module: erase the width expectations, then compile. -/
def compileDecomp (o : Options) (m : Module DecompInfo) : Except Error ByteArray := do
  let out ← toOutput o (m.mapInfo DecompInfo.erase)
  (Binary.outputBytes out).mapError .encode

end Silmaril.Wasm.Wax.Full.Pipeline
