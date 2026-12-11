module

public import Silmaril.Cli.Spec.Sqlar.Defs
public import Silmaril.Formats.Sqlite.Sqlar.Plan
public import Lean.Data.Json

/-! Bridge the CLI and format regions without making either depend on the other. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar
open Formats.Sqlite.Sqlar

/-- Parameters sent to the snapshot interpreter. -/
structure Input where
  archive : String
  root : String
  adds : Bool
  edit : Bool
  sources : List String
  compress : Bool
  deriving Lean.ToJson

structure Call where
  q : Request
  archive : String
  root : String
  native : Bool
  compress : Bool

def Call.input (c : Call) : Input :=
  let adds := c.q.op.adds
  ⟨c.archive, c.root, adds, !c.q.dryrun && (adds || c.q.op == .remove),
    if adds then c.q.names else [], c.compress⟩

def modes (m : Cli.Matches) : List Op :=
  let flags : List (String × Op) := [
    ("create", .create), ("insert", .insert), ("update", .update),
    ("list", .list), ("extract", .extract), ("delete", .remove), ("remove", .remove)]
  (flags.filter fun pair => m.flag pair.1).map Prod.snd

def choose (shell : Bool) : List Op → Except String Op
  | [op] => .ok op
  | [] => if shell then .error "operation required" else .ok .insert
  | _ => .error "conflicting operations"

def operands (shell : Bool) (op : Op) (m : Cli.Matches) : List String :=
  (m.strs "names").map fun s =>
    if shell && !op.adds then (s.dropEndWhile (· == '/')).toString else s

def call (shell : Bool) (m : Cli.Matches) (op : Op) (path : String) : Call :=
  { q := ⟨op, shell, operands shell op m, !shell || m.flag "glob",
      m.flag "verbose", shell && m.flag "dryrun"⟩
    archive := path, root := (m.str? "directory").getD "."
    native := m.flag "native", compress := shell || !m.flag "no-compress" }

def needsNames (op : Op) : Bool :=
  op == .remove || (op.adds && op != .create)

def Applicable (m : Cli.Matches) (op : Op) : Prop :=
  (m.flag "native" → op = .list) ∧ (m.flag "no-compress" → op.adds) ∧
  (m.flag "glob" → ¬op.adds) ∧ ((m.str? "directory").isSome → op.adds ∨ op = .extract)
  deriving Decidable

def translate (shell : Bool) (m : Cli.Matches) : Except String Call :=
  match choose shell (modes m), m.str? (if shell then "file" else "archive") with
  | .error msg, _ => .error msg
  | .ok _, none => .error "archive required"
  | .ok op, some path =>
    let c := call shell m op path
    if path = "" ∨ c.root = "" then .error "empty archive or directory path"
    else if needsNames op ∧ c.q.names = [] then .error "member operand required"
    else if ¬Applicable m op then .error "option does not apply to this operation"
    else .ok c

def Translates (shell : Bool) (m : Cli.Matches) (c : Call) : Prop :=
  (modes m = [c.q.op] ∨ (modes m = [] ∧ shell = false ∧ c.q.op = .insert)) ∧
  m.str? (if shell then "file" else "archive") = some c.archive ∧
  c.archive ≠ "" ∧ c.root ≠ "" ∧ (needsNames c.q.op → c.q.names ≠ []) ∧
  Applicable m c.q.op ∧ c = call shell m c.q.op c.archive

def dialect (argv : List String) : Bool := argv.head? == some "ar"

def words (argv : List String) : List String :=
  if dialect argv then Cli.Spec.Sqlar.normalize (argv.drop 1) else argv

def grammar (shell : Bool) : Cli.Command :=
  if shell then Cli.Spec.Sqlar.shell else Cli.Spec.Sqlar.standalone

inductive Front where
  | run (c : Call)
  | stop (text : Option (Cli.Channel × String)) (code : UInt32)

def dispatch (shell : Bool) : Cli.Outcome → Front
  | .run m => match translate shell m with
    | .ok c => .run c
    | .error msg => .stop (some (.stderr, "sqlar-lean: " ++ msg)) 2
  | out => .stop (out.text (grammar shell)) (out.exitCode?.getD 0).toUInt32

/-- Neither grammar declares environment variables or a version. -/
def parse (argv : List String) : Front :=
  let sh := dialect argv
  dispatch sh (Cli.interpret (grammar sh) (fun _ => none) (words argv))

/-- Acceptance in terms of the shared inductive token grammar, resolution,
and unique operation with applicable options. -/
def Accepted (argv : List String) (c : Call) : Prop :=
  let sh := dialect argv
  ∃ f rest m, Cli.Scans (grammar sh) (words argv) (f, rest) ∧
    Cli.helpPath (f :: rest) [] = none ∧
    Cli.resolveOutcome (grammar sh) (fun _ => none) (f :: rest) = .run m ∧
    Translates sh m c

end Silmaril.Apps.Sqlar
